from pathlib import Path as P
import sys,re
if not __debug__:raise RuntimeError('keep assertions')
records=[list(map(int,row.split())) for row in P('positive/witness.txt').read_text('ascii').splitlines()]
assert len(records)==35368
p=P('lean/T4ZZZNodes.lean')
doc=p.read_text('utf8').split('-- generated data')[0].rstrip()+'\n\n-- generated data\n'
base=P('lean')
idx=0
def replace(hit):
 global idx
 count=int(hit[1])
 word=int(hit[2],16)
 aux=0
 for i in range(count):
  _,m,_,a,b,g,k,z=records[idx][:8]
  assert 0<k<512 and g==16
  assert [word%(1<<24),(word>>24)%(1<<24),(word>>48)%1024,(word>>58)%4]==[a,b,m,z]
  word>>=193
  aux+=k<<(9*i)
  idx+=1
 assert word==0
 return '(.leaf %d 0x%x)'%(count,aux)
for i in range(34):
 q=(base/f'T4W{i+1:02d}.lean').read_text('utf8')
 expr=q.split(' : Tree := ')[1].split('\ntheorem tested')[0].strip()
 data=re.sub(r'\(\.leaf (\d+) (0x[0-9a-f]+)\)',replace,expr)
 doc+=f'def cut{i} : Tree := {data}\ntheorem cert{i} : stopOK data{i} cut{i} = true := by decide +kernel\n'
assert idx==35368
doc+='\ndef Logged (tr ct : Tree) := '+' ∨\n'.join(f'(tr=data{i} ∧ ct=cut{i})' for i in range(34))+'\n'
doc+="""
theorem with_stop {s t tr w} (h : Listed s t tr) (hw : Stored tr w) :
    ∃ ct j, Logged tr ct ∧ Pair tr ct w j ∧ fits w j = true := by
  have kt : ∃ ct, Logged tr ct ∧ stopOK tr ct = true := by
    unfold Listed at h
    unfold Logged
"""
doc+='    rcases h with '+' | '.join(['⟨_,_,rfl⟩']*34)+'\n'
for i in range(34):
 item='⟨rfl,rfl⟩' if i==33 else '(Or.inl ⟨rfl,rfl⟩)'
 doc+=f'    · exact ⟨cut{i},'+'(Or.inr '*i+item+')'*i+f',cert{i}⟩\n'
doc+="""
  obtain ⟨ct,mem,ok⟩ := kt
  obtain ⟨j,m,f⟩ := stop_spec hw ok
  exact ⟨ct,j,mem,m,f⟩
end T4.Witness
#print axioms T4.Witness.chk_spec
#print axioms T4.Witness.stop_spec
#print axioms T4.Witness.with_stop
"""
if '--write' in sys.argv:p.write_text(doc,encoding='utf8')
assert doc==p.read_text('utf8')
print('Matched every one of',idx,'recorded stop indices to its R1 block and position.')

