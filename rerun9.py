"""Instrument R1's exact source. The main executable emits one summary per trial."""
from pathlib import Path
import os,sys,subprocess,shutil
if not __debug__:raise RuntimeError("Do not disable assertions")
here=Path(__file__).resolve().parent
os.chdir(here)
exec(Path('trace8.py').read_text('utf8').split('def compute():')[0])
replace('if(box(m,a,b,mesh)){',r'''int before=nstep;nh=-1;why=-1;
  bool accepted=box(m,a,b,mesh);
  int ia=int((a+.75)*8192),ib=int((b+.75)*8192);
  require(a+.75==ia/8192.&&b+.75==ib/8192.);
  printf("@%d %d %d %d %d %d %d %d %d\n",m,om,hi_m,ia,ib,mesh,nstep-before,nh,why);
  if(accepted){''')
replace('c.t=t;',r'''c.t=t;
  int scale=int(t*8192);
  int top=int((du+.75)*8192);
  int unit=8192/mesh;
  int jump=top-6144-24*8192;
  int start=jump>unit?jump:unit;
  require(mesh==16 && t==scale/8192. && scale==(n?start+(n-1)*unit:0));
  if(n>1)require(t-g[n-1].t<=g[n-1].t);''')
replace('c.b=BL;c.B=BU;',r'''c.b=BL;c.B=BU;
   require(al<=al2 && al>=0 && BL>=0 && c.A<=c.ah && c.h>0 && dh>0 && dz<=Dz);''')
replace('static Cell g[100000];','static Cell g[100000];\nstatic UInt pass1,pass2,pass3,pass4;')
replace('nstep++;','++pass1;nstep++;')
replace('for(int i=n-1;i>0;--i){','for(int i=n-1;i>0;--i){++pass2;')
replace('Iv dH=U(c.H-o.h),dh=L(c.h-o.H);','++pass3;Iv dH=U(c.H-o.h),dh=L(c.h-o.H);')
replace('Iv EE=1e55,E1=1e55;', '++pass4;Iv EE=1e55,E1=1e55;')
def instrument():
 global t
 start=t.index("inline Iv operator+")
 end=t.index("inline bool operator<",start)
 old=t[start:end]
 for a,b in [("operator+","fastAdd"),("operator-","fastSub"),("operator*","fastMul"),("operator/","fastDiv"),("sq(","fastSqr("),("R(","fastRoot(")]:
    old=old.replace(a,b)
 t=t[:start]+old+Path('dyadic.hpp').read_text('utf8')+r'''
inline Iv operator+(Iv a,Iv b){Iv r=fastAdd(a,b);checkAdd(a,b,r);return r;}
inline Iv operator-(Iv a,Iv b){Iv r=fastSub(a,b);checkAdd(a,Iv(-b.h,-b.l),r);return r;}
inline Iv operator*(Iv a,Iv b){Iv r=fastMul(a,b);checkMul(a,b,r);return r;}
inline Iv operator/(Iv a,Iv b){Iv r=fastDiv(a,b);checkDiv(a,b,r);return r;}
inline Iv sq(Iv a){Iv r=fastSqr(a);checkSqr(a,r);return r;}
inline Iv R(Iv a){Iv r=fastRoot(a);checkRoot(a,r);return r;}
''' +t[end:]
 replace('selftest();','selftest();adds=prods=divs=squares=roots=0;')
 replace('total+=nleaf;steps+=nstep;',r'''total+=nleaf;steps+=nstep;
  printf("!%d %d %llu %llu %llu %llu %llu %llu %llu %llu %llu\n",m,hi_m,pass1,pass2,pass3,pass4,adds,prods,divs,squares,roots);''')
def generate(verify=True):
 if verify:instrument()
 with tempfile.TemporaryDirectory(prefix='t4-exact-') as d:
    file=Path(d)/'audit.cpp'
    file.write_text(t,encoding='utf8')
    res=run(str(file),Path(d)/'audit.exe').splitlines()
 logs=[s for s in res if s and s[0] not in '@#!']
 assert '\n'.join(logs)==Path('positive/directed.log').read_text('ascii').strip()
 raw='\n'.join(s[1:] for s in res if s.startswith('#'))
 assert raw==Path('positive/witness.txt').read_text('ascii').strip()
 trials=[s[1:] for s in res if s.startswith('@')]
 assert sum(int(q.split()[6]) for q in trials)==16386668
 assert sum(int(q.split()[8])>=0 for q in trials)==35368
 f=Path('positive/trials9.txt')
 z='\n'.join(trials)+'\n'
 if f.exists(): assert f.read_text('ascii')==z
 else:f.write_text(z,encoding='ascii',newline='\n')
 print(len(trials),'trials. Raw terminal words and R1 diagnostics match.')
 if verify:
    info=[s[1:] for s in res if s.startswith('!')]
    assert len(info)==34
    print('Cumulative counts: mLower mUpper forwardNodes backwardSteps ratioSteps lossSteps addSub mul div sq sqrt')
    print('\n'.join(info))
    print('Total audited interval operations',sum(map(int,info[-1].split()[-5:])))
if __name__=='__main__':generate('--mesh' not in sys.argv)

