"""Exact rational audit of the crossing estimates for orders 4 through 14.
Run python -B audit/cutoffs.py in the extracted source directory.
This checks the constants against the actual initial and exit boxes in C.
The numerical integrations and their arithmetic assumptions are separate.
"""
from fractions import Fraction as Q
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Please enable assertions")

root=Path(__file__).resolve().parents[1]
def binary(s):
    return Q.from_float(float(s))

data=[
    (4,16,Q('2.5'),Q('2.501'),Q(2),64,30,100),
    (6,8,Q('2.0625'),Q('2.063'),Q(13,8),80,30,100),
    (8,4,Q(2),Q('2.01'),Q(23,16),80,60,500),
    (10,4,Q(2),Q('2.01'),Q(11,8),80,60,500),
    (12,4,Q(2),Q('2.01'),Q(21,16),80,60,500),
    (14,3,Q(2),Q('2.01'),Q(5,4),120,60,500),
]
for m,x,z,zmax,xend,rate,rr,jj in data:
    path=root/f"check_p{m}.c"
    if not path.exists():
        path=root/'early'/path.name
    s=re.sub(r'\s+', '', path.read_text('utf8'))
    d=m+1
    assert f'doublex=-{x};' in s
    assert f'Bbase=add(z,divi(n({x**d}.),{d}));' in s
    r=Q(2*d**3,3*m+2)
    j=Q(d**4,4*m+3)
    u=Q(d*d,(2*m+1)*x**(2*m+1))
    correction=Q(d,m*x**m)
    assert z+correction<zmax
    errors=[
        zmax*u, u, r/x**(3*m+2), j/x**(4*m+3),
        m*r/((2*m+2)*x**(2*m+2)),
        m*(3*r*r/(2*(5*m+4)*x**(5*m+4))+6*j/((3*m+3)*x**(3*m+3))),
    ]
    groups=re.search(r'Statea=\{add\(base,b\((\d+)\./(\d+)-([\de.-]+),(\d+)\./(\d+)(?:\+([\de.-]+))?\)\),'
                     r'b\(1-([\de.-]+),1\),b\(0,([\de.-]+)\),b\(0,([\de.-]+)\),bb\(([\de.-]+)\),bb\(([\de.-]+)\)\}',s)
    a,b,c,e,f,g,h,i,k,l,n=groups.groups()
    if m>=8:
        assert l=='5e-10'
    initial=[correction-binary(float(a)/float(b)-float(c)), 1-binary(1-float(h)),
             binary(i), binary(k), binary(l), binary(n)]
    assert binary(float(e)/float(f)+float(g or 0))>=correction
    assert all(err<box for err,box in zip(errors,initial)), (m,errors,initial)
    limit=2 if m==14 else 3
    assert f'while(x<{limit})' in s
    assert f'if(x>={float(xend):g}&&' in s and 'a.u.h<1e-16' in s
    assert f'if(!(a.p.h<{rr}&&a.j.h<{jj}))' in s
    assert 'a.p=add(a.p,b(0,1e-9));a.v=add(a.v,bb(1e-8));a.t=add(a.t,bb(1e-7))' in s
    assert xend**(2*m+1)>4*m and xend**(2*m)/4>=rate
    # Integrate (limit+t)^k <= limit^k exp(kt/limit) against the exponential tail.
    def tail(power,decay):
        assert limit*decay>power
        return Q(limit**(power+1),limit*decay-power)
    uend=binary("1e-16")
    assert 4*uend*(limit**m+m*tail(m-1,rate))<binary("1e-9")
    assert 16*uend*uend*tail(4*m,2*rate)<Q("1e-9")
    assert m*uend*tail(m-1,rate)*(rr+1)<binary("1e-8")
    assert m*uend*tail(m-1,rate)*(Q(3,2)*(rr+1)**2+6*(jj+1))<binary("1e-7")
    print(f"order {m}: initial and tail constants verified")
