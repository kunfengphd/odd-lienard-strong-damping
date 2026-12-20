"""Convert witness.txt exactly to Lean numerals. No rounded display decimals."""
from trace8 import *
def payload(test=False):
 groups={}
 for line in Path('positive/witness.txt').read_text('ascii').splitlines():
  s,m,t,a,b,g,n,k,i,j=map(int,line.split())
  x,y=val(i)*2**64+2**66,val(j)*2**64
  assert x.denominator==y.denominator==1
  assert 0<=a<b<2**24 and 0<=m<1024 and 0<=k<4 and 0<=x<2**67 and 0<=y<2**66
  p=a+(b<<24)+(m<<48)+(k<<58)+(int(x)<<60)+(int(y)<<127)
  groups.setdefault((s,t),[]).append((a,p))
 def tree(li):
  if len(li)<=32:
   return '(.leaf %d 0x%x)'%(len(li),sum(x<<(193*i) for i,(a,x) in enumerate(li)))
  k=len(li)//2
  return '(.join %d\n%s\n%s)'%(li[k][0],tree(li[:k]),tree(li[k:]))
 doc=Path('coverage/base.txt').read_text('utf8')+'\n'
 terms=[]
 for ix,((s,t),li) in enumerate(groups.items()):
  if test and ix>=2:break
  doc+=f'\ndef data{ix} : Tree := {tree(li)}\n'
  doc+=f'theorem tested{ix} : check {s} {t} 0 (endAt {t}) data{ix} = true ∧ size data{ix} = {len(li)} := by decide +kernel\n'
  terms.append((ix,s,t))
 doc+="""
def Listed (s t : Nat) (tr : Tree) : Prop :=
""" + ' ∨\n'.join(f' (s={s} ∧ t={t} ∧ tr=data{ix})' for ix,s,t in terms)+'\n'
 doc+=f"""
theorem coverage (m j : Nat) (lo : 16 ≤ m) (hi : m ≤ {terms[-1][-1]})
    (even : m % 2 = 0) (dom : j < endAt m) :
    ∃ s t tr w, Listed s t tr ∧ s ≤ m ∧ m ≤ t ∧ Stored tr w ∧ Hit m j w := by
"""
 # Use the successful per-block checks as proof terms. No untrusted decision procedure.
 for ix,s,t in terms:
  if ix+1<len(terms): doc+=f'  by_cases h{ix} : m ≤ {t}\n'
  lead='  · ' if ix+1<len(terms) else '  '
  pad=' '*len(lead)
  doc+=lead+f'have low : {s} ≤ m := by omega\n'
  doc+=pad+f'have up : m ≤ {t} := by omega\n'
  doc+=pad+f'have h : j < endAt {t} := by unfold endAt at *; omega\n'
  doc+=pad+f'obtain ⟨w,w1,w2⟩ := sound tested{ix}.1 low even (Nat.zero_le j) h dom\n'
  doc+=pad+f'refine ⟨{s},{t},data{ix},w,?_,low,up,w1,w2⟩\n'
  term='⟨rfl,rfl,rfl⟩'
  if ix+1<len(terms):term='(Or.inl '+term+')'
  doc+=pad+'exact '+'(Or.inr '*ix+term+')'*ix+'\n'
 doc+="""
end T4.Witness
#print axioms T4.Witness.run_sound
#print axioms T4.Witness.sound
#print axioms T4.Witness.coverage
"""
 return doc
if __name__=='__main__':
 print('Use python -B blocks.py to check the split modules.')
