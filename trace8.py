"""Compile the original algorithm with a witness for each final box, then check all projections."""
from pathlib import Path
import re,sys,hashlib,tempfile,subprocess,os,shutil
from fractions import Fraction as Q
if not __debug__:raise RuntimeError('keep assertions')
root=Path(__file__).resolve().parent
os.chdir(root)
exec((root/'run_uniform.py').read_text('utf8').split('with tempfile.')[0])
t=Path('positive/directed.cpp').read_text('utf8')
def replace(a,b):
 global t
 assert t.count(a)==1
 t=t.replace(a,b)
replace('#include "incoming.h"','#include "'+(root/'positive/incoming.h').as_posix()+'"')
replace('static double ls;',r'''static double ls;
extern int hi_m;
static double lastx,lasty;
static int why,om,nh;
static void emit(int first,double a,double b,int mesh){
 int i=int((a+.75)*8192),j=int((b+.75)*8192);
 require(a+.75==i/8192. && b+.75==j/8192. && j>i);
 printf("#%d %d %d %d %d %d %d %d %llu %llu\n",first,om,hi_m,i,j,mesh,nh,why,
    __builtin_bit_cast(UInt,lastx),__builtin_bit_cast(UInt,lasty));
}''')
replace('int Mx=hi_m;','int Mx=hi_m;om=m;')
replace('if(F<=0||vmax<=1)return true;',r'''if(F<=0||vmax<=1){
    nh=n;why=(F<=0?0:1);lastx=(F<=0?F:vmax).point();lasty=0.;return true;}''')
replace('ls=U(total/target).point();return true;','ls=U(total/target).point();why=2;lastx=total.point();lasty=target.point();nh=i;return true;')
replace('nleaf++;','emit(m,a,b,mesh);nleaf++;')
def compute():
 with tempfile.TemporaryDirectory(prefix='t4-8-') as d:
  c=Path(d)/'trace.cpp';c.write_text(t,encoding='utf8')
  res=run(str(c),Path(d)/'trace.exe').splitlines()
 log='\n'.join(s for s in res if not s.startswith('#'))
 assert log==Path('positive/directed.log').read_text('ascii').strip()
 raw='\n'.join(s[1:] for s in res if s.startswith('#'))+'\n'
 assert len(raw.splitlines())==35368
 f=Path('positive/witness.txt')
 if f.exists():assert raw==f.read_text('ascii')
 else:f.write_text(raw,'ascii',newline='\n')
def val(k):
 e=(k>>52)&2047
 assert e<2047
 fr=(k%(2**52)+(2**52 if e else 0))
 return (-1 if k>>63 else 1)*fr*Q(2)**(max(e,1)-1075)
def audit(f='positive/witness.txt'):
 r={m:[] for m in range(16,1000,2)}
 counts=[0]*3
 mx=Q(0);xmax=0
 blocks={};total=0
 for line in Path(f).read_text('ascii').splitlines():
  start,lo,hi,a,b,g,n,k,i,j=map(int,line.split())
  assert 16<=start<=lo<=hi<=998 and start%2==lo%2==hi%2==0
  assert 0<=a<b<=(hi+1)*8192+6144 and g in [16,32,64,128,256,512] and n>0
  assert start==lo or a>8192*(lo-1)+6144
  u,v=val(i),val(j)
  if k==0: assert u<=0
  elif k==1:assert 0<=u<=1
  else:
   assert k==2 and 0<=u and 32*u<31*v
   mx=max(mx,u/v)
  counts[k]+=1
  for m in range(lo,hi+1,2):
   end=(m+1)*8192+6144
   if a<end:r[m].append((a,min(b,end)))
  blocks.setdefault((start,hi),[]).append((a,b,k,i,j))
  total+=1
 for m,cells in r.items():
  left=0
  for a,b in sorted(cells):
   assert a==left and b>a,(m,left,a,b)
   left=b
  assert left==8192*(m+1)+6144
 print('All 492 closed d intervals exactly tiled. Final boxes',total,'blocks',len(blocks),'cases',counts,flush=True)
 print('Exact largest ratio',mx,'approximately',float(mx),'exact gap from 31/32',Q(31,32)-mx)
 print('Most refined projected count',max(map(len,r.values())), 'total',sum(map(len,r.values())))
 return blocks
if __name__=='__main__':
 if '--stored' not in sys.argv:compute()
 audit()

