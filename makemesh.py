from pathlib import Path
from collections import Counter
import sys
if not __debug__:raise RuntimeError('assertions required')
source=Path('positive/trials9.txt')
T=[list(map(int,r.split())) for r in source.read_text('ascii').splitlines()]
W=[list(map(int,r.split())) for r in Path('positive/witness.txt').read_text('ascii').splitlines()]
assert len(T)==35434 and [x[:6]+x[7:] for x in T if x[8]>=0]==[x[:8] for x in W]
def mesh(b):return min(482,85+b//512)
A={};retry=[]
allcost=0
for s,m,t,a,b,g,n,k,z in T:
 assert 0<=a<b and a%512==b%512==0 and g==16 and n==mesh(b)
 assert 1<=k<n if z>=0 else k==-1
 assert z==2 or z<0 or k==n-1
 allcost+=n
 if z<0:retry.append(b)
 else:A[s,t]=A.get((s,t),0)+n
def treecheck(i,s,t,a,b):
 r,m,u,l,h,g,n,k,z=T[i]
 assert (s,t,a,b)==(r,u,l,h)
 assert m==min(x for x in range(s,t+1,2) if (x+1)*8192+6144>=a)
 if z>=0:return i+1
 assert b-a in (1024,2048)
 mid=(a+b)//2
 return treecheck(treecheck(i+1,s,t,a,mid),s,t,mid,b)
j=0
for s,t in A:
 for a in range(0,(t+1)*8192+6144,2048):
  j=treecheck(j,s,t,a,a+2048)
assert j==len(T) and sum(A.values())==16370812 and len(A)==34
assert len(retry)==66 and sum(map(mesh,retry))==15856 and allcost==16386668
print('Exact subdivision tree count and node positions checked. Trials',len(T),'accepted',len(W),'discarded attempts',len(retry))
print('Accepted and retry nodes',sum(A.values()),sum(map(mesh,retry)),'total',allcost)
print('Accepted forward edges',sum(A.values())-len(W),'loss stopping indices',sum(w[6] for w in W if w[7]==2))
p=Path('lean/T4ZZZMesh.lean')
doc=p.read_text('utf8').split('-- generated data')[0].rstrip()+'\n\n-- generated data\n'
for i,count in enumerate(A.values()):
 doc+=f'theorem grid{i} : work data{i} = {count} ∧ onGrid data{i} = true := by decide +kernel\n'
doc+='\ndef retryEnds : List Nat := ['+','.join(map(str,retry))+']\n'
doc+="""
theorem retries : retryEnds.length = 66 ∧ (retryEnds.map nodes).sum = 15856 ∧
    retryEnds.all (fun b => b%512 == 0) = true := by decide +kernel
"""
doc+='\ntheorem accepted : '+' + '.join('work data'+str(i) for i in range(34))+' = 16370812 := by\n  rw ['+', '.join('grid'+str(i)+'.1' for i in range(34))+']\n'
doc+='\ntheorem all_nodes : ('+' + '.join('work data'+str(i) for i in range(34))+') + (retryEnds.map nodes).sum = 16386668 := by\n  rw [accepted,retries.2.1]\n'
doc+='\ntheorem aligned {s t : Nat} {tr : Tree} (h : Listed s t tr) : onGrid tr = true := by\n  unfold Listed at h\n  rcases h with '+' | '.join(['⟨_,_,rfl⟩']*34)+'\n'
for i in range(34): doc+=f'  · exact grid{i}.2\n'
doc+="""
theorem stored_grid {s t tr w} (h : Listed s t tr) (hw : Stored tr w) :
    right w % 512 = 0 := onGrid_ok hw (aligned h)

end T4.Witness
"""
for key in ['mesh_sound','runGrid_ok','onGrid_ok','accepted','retries','all_nodes','aligned','stored_grid']:
 doc+='#print axioms T4.Witness.'+key+'\n'
if '--write' in sys.argv:p.write_text(doc,encoding='utf8')
assert p.read_text('utf8')==doc

