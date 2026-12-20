"""Test dyadic.hpp against independent binary64-to-Fraction conversions.
No orbit or mesh is evaluated. Python 3.10+ and clang++ with unsigned __int128.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import inf, isfinite, ldexp, nextafter, sqrt
import hashlib, itertools, os, random, shutil, struct, subprocess, tempfile

if not __debug__:
    raise RuntimeError("Run Python without -O")
base = Path(__file__).resolve().parent
hdr = base / "dyadic.hpp"
seed = 47098001
rng = random.Random(seed)

# Feed raw IEEE words via a small text reader. The header under test
# is imported without replacing its termination paths or bit algorithms.
harness = r'''
extern "C" int getchar(void);
extern "C" int printf(const char*,...);
extern "C" void exit(int);
using UInt = unsigned long long;
struct Iv { double l,h; };
#include "dyadic.hpp"
bool readWord(UInt &x) {
 int c=getchar();
 while(c>=0 && c<=32)c=getchar();
 if(c<0)return false;
 x=0;
 do {
   if(c<'0'||c>'9')exit(121);
   x=x*10+UInt(c-'0');c=getchar();
 } while(c>32);
 return true;
}
int main() {
 UInt mode,x,accepted=0;
 while(readWord(mode)) {
    double z[6];
    for(double &a:z) {
       if(!readWord(x))exit(122);
       a=__builtin_bit_cast(double,x);
    }
    Iv a={z[0],z[1]},b={z[2],z[3]},r={z[4],z[5]};
    switch(mode){
     case 0: printf("%d %d\n",acmp(z[0],z[1],z[2]),pcmp(z[0],z[1],z[2]));break;
     case 1: checkAdd(a,b,r);break;
     case 2: checkMul(a,b,r);break;
     case 3: checkDiv(a,b,r);break;
     case 4: checkSqr(a,r);break;
     case 5: checkRoot(a,r);break;
     case 6: checkAdd(a,Iv{-b.h,-b.l},r);break;
     default:exit(123);
    }
    if(mode)++accepted;
 }
 printf("accepted %llu\n",accepted);
}
'''

def compile_harness(d):
    src, exe = d / "compare.cpp", d / "compare.exe"
    src.write_text(harness, encoding="ascii")
    flags = ["-O3","-ffp-contract=off","-fno-fast-math","-std=c++17",
             "-fno-exceptions","-fno-rtti","-I",str(base)]
    root=Path.home()/".elan/toolchains/leanprover--lean4---v4.34.0-rc2"
    if os.name=="nt" and (root/"bin/clang.exe").exists():
        cc=[str(root/"bin/clang.exe"),f"--sysroot={root}","-fuse-ld=lld",f"-L{root}/lib","-x","c++"]
        os.environ["PATH"]=str(root/"bin")+os.pathsep+os.environ["PATH"]
    else:
        cc=[os.getenv("CXX") or shutil.which("clang++") or "g++"]
    subprocess.run([*cc,*flags,str(src),"-o",str(exe)],check=True)
    return exe

def bits(x): return struct.unpack(">Q", struct.pack(">d",x))[0]
def dbl(u): return struct.unpack(">d", struct.pack(">Q",u))[0]
def line(mode, *z):
    return (" ".join(map(str,[mode,*map(bits,z),*[0]*(6-len(z))]))+"\n").encode("ascii")
def sign(x): return (x>0)-(x<0)
def arbitrary():
    while True:
        x=dbl(rng.getrandbits(64))
        if isfinite(x): return x
def around(x):
    return [z for z in (nextafter(x,-inf),x,nextafter(x,inf)) if isfinite(z)]
def triples():
    positive=[0.,dbl(1),dbl(2),dbl(2**52-1),dbl(2**52),dbl(2**52+1),
              2.**-106,2.**-105,2.**-53,2.**-52,*around(1.),2.,2.**53,
              dbl(0x7fefffffffffffff)]
    yield from itertools.product(positive+[-x for x in positive],repeat=3)
    for _ in range(10000):
        a,b=arbitrary(),arbitrary()
        yield a,b,arbitrary()
        # Stress both kinds of rounding boundaries, plus exact cancellation.
        s,p=a+b,a*b
        if isfinite(s):
            for c in around(s): yield a,b,c
        if isfinite(p):
            for c in around(p): yield a,b,c
        yield a,-a,arbitrary()

def empirical_intervals():
    # Exponents keep each exact result in the finite range, including division.
    def small(): return ldexp(1+rng.random(),rng.randrange(-480,481))
    def signed(): return rng.choice((-1,0,1))*small()
    for _ in range(1200):
        al,ah=sorted((signed(),signed()))
        bl,bh=sorted((signed(),signed()))
        dl,dh=sorted((small(),small()))
        a,b,d=(al,ah),(bl,bh),(dl,dh)
        for code,den,op in [(1,b,Q.__add__),(2,b,Q.__mul__),(3,d,Q.__truediv__),(6,b,Q.__sub__)]:
            values=[op(Q(x),Q(y)) for x in a for y in den]
            low,high=min(values),max(values)
            l,h=nextafter(float(low),-inf),nextafter(float(high),inf)
            assert Q(l)<=low<=high<=Q(h)
            yield line(code,*a,*den,l,h)
        sq=[Q(x)**2 for x in a]
        if al<=0<=ah:sq.append(Q(0))
        l=max(0.,nextafter(float(min(sq)),-inf))
        h=nextafter(float(max(sq)),inf)
        assert Q(l)<=min(sq)<=max(sq)<=Q(h)
        yield line(4,*a,0.,0.,l,h)
        l=max(0.,nextafter(sqrt(dl),-inf))
        h=nextafter(sqrt(dh),inf)
        assert Q(l)**2<=Q(dl)<=Q(dh)<=Q(h)**2
        yield line(5,*d,0.,0.,l,h)

def tests(exe):
    packet=bytearray()
    expected=[]
    for a,b,c in triples():
        x,y,z=Q(a),Q(b),Q(c)
        expected.append((sign(x+y-z),sign(x*y-z)))
        packet+=line(0,a,b,c)
    n=0
    for msg in empirical_intervals():
        packet+=msg
        n+=1
    p=subprocess.run([str(exe)],input=packet,stdout=subprocess.PIPE,check=True)
    rows=p.stdout.splitlines()
    assert rows[-1]==f"accepted {n}".encode() and len(rows)==len(expected)+1
    for j,v in enumerate(expected):
        assert v==tuple(map(int,rows[j].split())), (j, v, rows[j])
    print("Finite triples",len(expected),"exact Fraction sign comparisons",2*len(expected))
    print("Accepted enclosed intervals",n,"in six operation classes")
    up=lambda x:nextafter(x,inf)
    dn=lambda x:nextafter(x,-inf)
    # Exact endpoints are integers or dyadics. Every non-domain mutation
    # displaces a required bound inward by exactly one binary64 step.
    bad=[(32,1,1,2,3,4,up(4),6),(32,1,1,2,3,4,4,dn(6)),
         (32,6,1,2,3,4,up(-3),-1),(33,2,1,2,3,4,3,dn(8)),
         (34,2,-2,3,-4,5,up(-12),15),(34,2,-2,3,-4,5,-12,dn(15)),
         (35,3,-4,-2,2,4,up(-2),-.5),(35,3,-4,-2,2,4,-2,dn(-.5)),
         (35,3,1,2,2,4,up(.25),1),(35,3,1,2,2,4,.25,dn(1)),
         (35,3,-1,1,0,1,-1,1),(36,4,-3,1,0,0,0,dn(9)),
         (37,4,-3,1,0,0,up(0),9),(38,5,4,9,0,0,up(2),3),
         (38,5,4,9,0,0,2,dn(3)),(38,5,-1,4,0,0,0,2),
         (31,0,inf,1,2),(31,0,float("nan"),1,2)]
    for code,*args in bad:
        result=subprocess.run([str(exe)],input=line(*args),stdout=subprocess.PIPE)
        assert result.returncode==code,(args,code,result.returncode)
    print("Rejected invalid enclosures, domains or nonfinite words",len(bad))
    print("All expected exit codes 31 through 38 observed.")

if __name__=="__main__":
    print("dyadic.hpp sha256",hashlib.sha256(hdr.read_bytes()).hexdigest())
    print("Generator seed",seed)
    with tempfile.TemporaryDirectory(prefix="t4-dyadic-test-") as t:
        tests(compile_harness(Path(t)))

