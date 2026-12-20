from project8 import payload
from pathlib import Path
import sys,re
def modules():
 s=payload()
 front,tail=s.split('\ndef Listed ')
 pre,*blk=front.split('\ndef data')
 assert len(blk)==34
 yield 'T4W00',pre.rstrip()+'\nend T4.Witness\n#print axioms T4.Witness.run_sound\n#print axioms T4.Witness.sound\n'
 imports=''
 for i,b in enumerate(blk):
  name=f'T4W{i+1:02d}'
  imports+=f'import {name}\n'
  out='import T4W00\nset_option maxRecDepth 4096\nset_option maxHeartbeats 0\nnamespace T4.Witness\n'
  out+='def data'+b.rstrip()+'\nend T4.Witness\n#print axioms T4.Witness.tested'+str(i)+'\n'
  yield name,out
 body=tail.split('end T4.Witness')[0]
 sizes=[int(x) for x in re.findall(r'∧ size data\d+ = (\d+)',s)]
 assert len(sizes)==34 and sum(sizes)==35368
 joins=' + '.join(f'size data{i}' for i in range(34))
 proof='rw ['+', '.join(f'tested{i}.2' for i in range(34))+']'
 out=imports+'set_option maxRecDepth 8192\nset_option maxHeartbeats 0\nnamespace T4.Witness\ndef Listed '+body
 out+=f'\ntheorem count : {joins} = 35368 := by\n  {proof}\n'
 out+='end T4.Witness\n#print axioms T4.Witness.coverage\n#print axioms T4.Witness.count\n'
 yield 'T4Witness',out
if __name__=='__main__':
 for name,s in modules():
  f=Path('lean')/(name+'.lean')
  if '--write' in sys.argv: f.write_text(s,encoding='utf8')
  assert f.read_text('utf8')==s
 print('All 34 Lean data blocks and the index agree with the raw log.')

