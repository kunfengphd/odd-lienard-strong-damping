"""Recompute dyadic radii and both types of increments from the R1 Iv operators."""
from pathlib import Path
import hashlib
import os
import shutil
import struct
import subprocess
import tempfile

if not __debug__:
    raise RuntimeError("Assertions must remain enabled")
home = Path(__file__).resolve().parent
root = home
src = root/"positive/directed.cpp"
source = src.read_text("utf8")
assert source.count('#include "incoming.h"') == 1
for text in ("c.h=L(R(2*t));c.H=U(R(2*t));", "dh=L(c.h-q.H),dH=U(c.H-q.h)",
             "dH=U(c.H-o.h),dh=L(c.h-o.H)"):
    assert text in source
prefix = source.split('#include "incoming.h"')[0]
cpp = prefix + r'''
static UInt word(Iv x) { return __builtin_bit_cast(UInt,x.point()); }
int main() {
  selftest();
  double t0=0.;
  Iv h0=L(R(2*t0)),H0=U(R(2*t0));
  require(h0==0. && H0==0.);
  Iv hprev=h0,Hprev=H0;
  for(int k=1;k<=16468;++k){
    double t=k/16.;
    require(t*16==k);
    Iv h=L(R(2*t)),H=U(R(2*t));
    Iv dh=L(h-Hprev),dH=U(H-hprev);
    Iv dh0=L(h-H0),dH0=U(H-h0);
    printf("%d %llu %llu %llu %llu %llu %llu\n",k,word(h),word(H),
           word(dh),word(dH),word(dh0),word(dH0));
    hprev=h;Hprev=H;
  }
}
'''

def compute():
    with tempfile.TemporaryDirectory(prefix="radii9-") as tmp:
        file=Path(tmp)/"radii.cpp"
        exe=Path(tmp)/"radii.exe"
        file.write_text(cpp,encoding="utf8")
        tc=Path.home()/".elan/toolchains/leanprover--lean4---v4.34.0-rc2"
        if os.name=="nt" and (tc/"bin/clang.exe").exists():
            cc=[str(tc/"bin/clang.exe"),f"--sysroot={tc}","-fuse-ld=lld",f"-L{tc}/lib","-x","c++"]
            os.environ["PATH"]=str(tc/"bin")+os.pathsep+os.environ["PATH"]
        else:
            cc=[os.getenv("CXX") or shutil.which("clang++") or "g++"]
        subprocess.run([*cc,"-O3","-fno-fast-math","-ffp-contract=off","-std=c++17",
                        "-fno-exceptions","-fno-rtti",str(file),"-o",str(exe)],check=True)
        return subprocess.check_output([str(exe)]).splitlines()

Q=1<<62
def integer(w):
    assert 0 < w < (2047<<52)
    f=struct.unpack(">d",struct.pack(">Q",w))[0]
    p,q=f.as_integer_ratio()
    assert Q%q==0
    y=p*(Q//q)
    # Independent reconstruction from the unsigned bit fields.
    j,m=divmod(w,1<<52)
    assert 1<=j<2047
    assert y*((1<<1075)) == Q*((1<<52)+m)*(1<<j)
    return y

def verify():
    data=compute()
    assert len(data)==16468
    prevlo=prevhi=0
    rows=[]
    for expected,line in enumerate(data,1):
        k,*words=map(int,line.split())
        assert k==expected and len(words)==6
        h,H,dh,dH,dh0,dH0=map(integer,words)
        lo,hi,stepLo,stepHi,jumpLo,jumpHi=words
        assert hi==lo+2 and jumpLo+1==lo and jumpHi-1==hi
        center=integer(lo+1)
        target=k*Q*Q//8  # 2*(k/16) on the squared scale
        assert 8*target==k*Q*Q
        assert h*h<target<H*H
        assert (h+center)**2<4*target<(center+H)**2
        assert h>prevhi and h<H
        assert 0<dh<h-prevhi<=H-prevlo<dH
        assert 0<dh0<h<H<dH0
        # Exact pre-enlargement differences. The two adjacent radii
        # are within a factor of two for k>=2, and k=1 subtracts zero.
        if k>1: assert H<=2*prevlo
        assert integer(stepLo+1)==h-prevhi
        assert integer(stepHi-1)==H-prevlo
        if k==1: assert (dh,dH)==(dh0,dH0)
        rows.append((k,h,H,dh,dH,dh0,dH0))
        prevlo,prevhi=h,H
    blob="".join(" ".join(map(str,row))+"\n" for row in rows).encode("ascii")
    out=home/"positive/radii9.txt"
    if out.exists(): assert out.read_bytes()==blob
    else: out.write_bytes(blob)
    assert [tuple(map(int,r.split())) for r in out.read_bytes().splitlines()]==rows
    print("directed.cpp sha256",hashlib.sha256(src.read_bytes()).hexdigest())
    print("k=1..16468; t=k/16; scale=2^62. Headerless columns k h H dh dH dh0 dH0.")
    print("Exact scaled values",6*len(rows),"square-root midpoint tests",len(rows))
    print("Adjacent and first increments checked against their exact differences and outward bit neighbors.")
    print("First",*rows[0])
    print("Last",*rows[-1])
    print("Maximum column bit widths",*(max(row[i] for row in rows).bit_length() for i in range(7)))
    print("Minimum adjacent lower increment",min(row[3] for row in rows))
    print("radii9.txt sha256",hashlib.sha256(blob).hexdigest())

if __name__=="__main__": verify()

