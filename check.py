"""Run with python -B check.py. These are arithmetic and file checks."""
from pathlib import Path
import re,subprocess,sys
from fractions import Fraction as F
if not __debug__:raise RuntimeError("Do not use -O")
root=Path(__file__).resolve().parent
files=sorted((root/'lean').glob('T4*.lean'))
log=(root/'lean'/'replay.log').read_text(encoding='utf8')
matched = re.findall(r'^kernel replay (\w+) (\d+)$',log,re.M)
assert {m for m,k in matched}==set(p.stem for p in files)
assert len(matched)==len(files) and len(files)==89
assert f'done {len(files)} modules, {sum(int(k) for m,k in matched)} entries' in log
assert 'sorryAx' not in log and 'warning:' not in log
names=set()
for p in files:
    t=p.read_text('utf8')
    assert not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',t)
    assert 'kernel replay '+p.stem+' ' in log
    names.update(re.findall(r'^#print axioms (\S+)',t,re.M))
printed=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",log)
empty = re.findall(r"'([^']+)' does not depend on any axioms",log)
assert len(printed)+len(empty)==len(names) and {x for x,_ in printed}|set(empty)==names
assert set(empty) >= {'T4.Orders.first_example'} | {f'T4.Witness.tested{i}' for i in range(34)}
for _,ax in printed:assert set(ax.split(', '))<=set(['propext','Quot.sound','Classical.choice'])
print(f'Stored log and {len(names)} axiom queries matched. For direct replay run python -B lean/run.py.')

for script in ['audit/cutoffs.py','negative/recheck8.py', 'blocks.py', 'challenge8.py', 'makemesh.py', 'makenodes.py', 'packrad.py']:
    print('Running',script,flush=True)
    subprocess.run([sys.executable,'-B',str(root/script)],cwd=root,check=True)
assert 4*8**4*F(1,4)**37*F(4,3)<F(1,10**15)
assert F(33,16)*F(99,10)-1>F(192,10)
assert F(13,8)**12/4>80 and F(55,32)**12/2>256
assert F(7,4)**36 < 6*10**8
for m,N in [(4,16),(6,8)]:
    C=m+1
    R=F(2*C**3,3*m+2)
    J=F(C**4,4*m+3)
    v=F(m*R,2*m+2)/N**(2*m+2)
    t=F(m,3*m+3)*(F(3,2)*R**2/N**(2*m+1)+6*J)/N**(3*m+3)
    assert v<([F(1,10**10),F(5,10**12)][m==6])
    assert t<([F(1,10**15),F(3,10**17)][m==6])
print('Order-four and order-six starting errors and cutoff constants checked.')

for m,y,z,w,e in [(8,F(101,64),F('.0143'),F('.0468'),700),(10,F(47,32),F('.0118'),F('.0385'),700),(12,F(45,32),F('.0092'),F('.0301'),1600),(14,F(87,64),F('.0075'),F('.0245'),2600)]:
    assert 1/(2*y**m)<z<w<2/y**m and y**(2*m+1)>4*m and y**(2*m)/2>e
    B=2*10**10 if m<12 else (5*10**10 if m==12 else 2*10**11)
    c=42 if m<12 else (52 if m==12 else 62)
    assert y**(6*m)<B and 6*m/y<c
    t=F(m,10**14)*(1+F(1,e)+B*(F(52,(e-c)**2)+F(32,(e-c)**3)))
    assert t<(F(1,10**5) if m<12 else (F(2,10**7) if m==12 else F(3,10**7)))
    rho=F(1,32 if m==8 else (64 if m<14 else 128))
    ybar=F(4,3) if m<12 else (F('1.26') if m<14 else F(5,4))
    rp={8:F(75,64),10:F(147,128),12:F(289,256),14:F(143,128)}[m]
    assert rp+F(1,8)+rho**2/2<ybar
    assert F(1,12)+rho*ybar**m/3<F(1,3)
    assert F(3,2)*rho*ybar**m<F(2,3)
    assert 3*rho*m*ybar**(m-1)<8
assert 8*8**4*F(1,4)**37*F(4,3)<F(1,10**15)
assert all(m+j+K+3 >= 66 for m in range(16,66,2) for j in range(m+2,66,2)
           for K in range(j+1,66,2) if (2*m-j)*(2*K+1)==j*(2*m+1))
assert 2*16+4==36 and len(range(16,1000,2))==492
print('Small orders through 14 checked. Intermediate block has 492 even orders.')
assert 8*8**4*F(1,4)**37*F(4,3)<F(1,10**15)
assert (2*16-20)*(2*27+1)==20*(2*16+1) and 16+20+27+3==66
print('Terminal cutoffs and resonance cost checked.')
for sc in ('engineering/impact.py','negative/negative16.py'):
    subprocess.run([sys.executable,'-B',str(root/sc)],check=True)
logs=[(root/'positive'/s).read_text('ascii') for s in ['directed.log','pos7.log']]
for text in logs:
    rows=re.findall(r'm=(\d+)\.\.(\d+) boxes=(\d+) cells=(\d+) max ratio=([.0-9]+)',text)
    assert len(rows)==34 and [m for a,b,*_ in rows for m in range(int(a),int(b)+1,2)]==list(range(16,1000,2))
    assert sum(int(row[2]) for row in rows)==35368
    assert sum(int(row[3]) for row in rows)==16386668
    assert all(F(row[-1])<F(31,32) for row in rows)
print("Stored logs cover all 492 even orders. For a fresh build run python -B run_uniform.py.")
