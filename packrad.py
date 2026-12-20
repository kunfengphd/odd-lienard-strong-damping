from pathlib import Path as P
import sys,re
d=P(__file__).resolve().parent
f=d/'lean/T4ZZZZRadii.lean'
src=f.read_text('utf8')
s=(d/'lean/T4ZZZMesh.lean').read_text('utf8')
v=s[s.index('def runGrid'):s.index('-- generated data')]
v=v.replace('runGrid','atMost').replace('onGrid','isBounded').replace('right p % 512 == 0','decide (right p ≤ 8388608)').replace('% 512 = 0','≤ 8388608').replace('beq_iff_eq','decide_eq_true_eq')
v+='\n'.join('theorem bt%d : isBounded data%d = true := by decide +kernel'%(i,i) for i in range(34))+'\n\n'
v+=s[s.index('theorem aligned'):s.index('end T4.Witness')].replace('aligned','top_global').replace('onGrid','isBounded').replace('stored_grid','record_top').replace('% 512 = 0','≤ 8388608')
v=re.sub(r'exact grid(\d+).2',r'exact bt\1',v)
v=v.replace('def atMost','-- BOUNDS\ndef atMost')
a=[]
prev=[0,0]
for ln in (d/'positive/radii9.txt').read_text('ascii').splitlines():
 k,*b=map(int,ln.split())
 assert k==len(a)+1 and len(b)==6
 g=b+prev
 assert all(0<=t<1<<68 for t in g)
 a.append(sum(x<<(68*i) for i,x in enumerate(g)))
 prev=b[:2]
assert len(a)==16468
def tree(lo,hi):
 if hi-lo<=64:
    n=sum(x<<(544*j) for j,x in enumerate(a[lo-1:hi-1]))
    return '(.leaf '+hex(n)+')'
 m=(lo+hi)//2
 return '(.branch '+str(m)+'\n'+tree(lo,m)+'\n'+tree(m,hi)+')'
data='-- DATA\ndef table : Chart :=\n'+tree(1,16469)+'\n\ntheorem certified : check table 1 16469 = true := by decide +kernel\n\n'
new=src[:src.index('-- DATA')]+data+src[src.index('def row (k'):src.index('-- BOUNDS')]+v+src[src.index('theorem retry_top'):]
if '--write' in sys.argv:f.write_text(new,'utf8',newline='\n')
else:assert new==src
print(len(a),'dyadic rows; width 544 bits; eight 68-bit lanes trace to radii9.txt.')
