"""Exact polynomial certificates. P denotes the normalised effective damping."""
from fractions import Fraction as F
from math import comb
def add(*pp):
    d={}
    for p in pp:
        for ij,c in p.items():d[ij]=d.get(ij,0)+c
    return {ij:v for ij,v in d.items() if v}
def shift(p,i=0,j=0,k=1):return {(a+i,b+j):c*k for (a,b),c in p.items()}
def mul(p,q):return add(*(shift(p,i,j,k) for (i,j),k in q.items()))
def dx(p):return add({(i-1,j):c*i for (i,j),c in p.items() if i},{(i,j-1):c*j for (i,j),c in p.items() if j})
def rot(p):
    return add({(i+1,j):c*(1+2*j) for (i,j),c in p.items()},{(i,j+1):-c*(2+2*j) for (i,j),c in p.items()})
def antid(p):
    q={}
    while max(j for (i,j) in p)>0:
        i,j=max(p,key=lambda x:x[1])
        t={(i,j-1):-p[i,j]/(2*j)}
        q=add(q,t);p=add(p,shift(rot(t),k=-1))
    return q,p
def norm(p):
    q,h=antid(p)
    g=mul(f,add(q,shift(dx(q),j=1,k=2)))
    b={(i,j+1):c/(2*(j+1)) for (i,j),c in g.items()}
    l=shift(mul(f,dx(b)),j=1,k=2)
    assert add(rot(q),h)==p
    assert {(i,j-1):c*2*j for (i,j),c in b.items()}==g
    return q,b,l,h
def sub(p,scale=0): # R,z -> R,z/R
    return {(i+j-scale,j):c for (i,j),c in p.items()}
def coeff(n,i,a,b,j):
    return sum(F(comb(i,k)*comb(j,k),comb(n,k))*a**(i-k)*(b-a)**k for k in range(min(i,j)+1))
def bern(p,a,b,c=0,d=1):
    m=max(i for i,j in p);n=max(j for i,j in p)
    assert all(i>=0 and j>=0 for i,j in p)
    l=[[coeff(m,i,F(a),F(b),j) for i in range(m+1)] for j in range(m+1)]
    t=[[coeff(n,i,F(c),F(d),j) for i in range(n+1)] for j in range(n+1)]
    x=[[sum(p.get((i,j),0)*ll[i] for i in range(m+1)) for j in range(n+1)] for ll in l]
    return [sum(v*w for v,w in zip(xx,tt)) for xx in x for tt in t]
def bounds(p,a,b,k=1):
    ll=[]
    for j in range(k):
        ll+=bern(p,a,b,F(j,k),F(j+1,k))
    return min(ll),max(ll)
def ab(p,a,b,k=1):return max(map(abs,bounds(p,a,b,k)))
if not __debug__:raise ValueError('Assertions required.')
p={(0,j):F(c,2646) for j,c in enumerate([2646,-5775,2345,-336,16])}
f={(0,j):c/(2*j+1) for (i,j),c in p.items()}
q,b,g,h=norm(shift(f,j=1,k=2))
d,e,l,m=norm(p)
assert dx(h)==m
av={(0,0):F(1,3024)}
for i in range(6,10):av=mul(av,{(1,0):F(1),(0,0):F(-i)})
assert h==shift(av,i=1)
def coord(p):return {(j,0):c for (i,j),c in p.items()}
def val(p,x):return sum(c*x**i for (i,j),c in p.items())
def univar(p,x0,x1,parts):
    return [e for i in range(parts) for e in bern(p,x0+(x1-x0)*F(i,parts),x0+(x1-x0)*F(i+1,parts))]
ff=coord(f)
pp=coord(p)
assert val(pp,0)>0>val(pp,1) and val(pp,5)>0
# Bound signed primitive as x=f(z)*sqrt(z).
ff2=shift(mul(ff,ff),i=1)
assert max(univar(ff2,0,5,64))<F(1,4)
assert min(univar(ff,0,2,32))>0
assert max(univar(ff2,2,5,64))<F(21,100)**2
v=F(15,4)**2
assert max(univar(ff2,0,v,64))<49
assert val(ff,13)>0 and val(ff2,13)>F('2.99')**2
assert val(ff,5)<0 and val(ff2,5)>F('.12')**2
assert F(17,69)>F('.49')**2
assert F('.49')*F('3.11')>2*(F('.5')+F('.21'))
# Sign of the averaged work and of the divergence.
for (a0,a1),caps in [((0,5),('1','.5','1')),((5,10),('.152','.018','.011')),((10,16),('7.27','21.1','2902'))]:
    for (poly,scale),cap in zip([(q,0),(b,1),(g,1)],caps):
        assert ab(sub(poly,scale),a0,a1,2)<=F(cap)
assert ab(sub(l),5,10,2)<F('.093')
assert ab(sub(f),0,16,2)<5
assert ab(sub(f),5,10,2)<=1
for i in range(6,10):
    lo,hi=bounds(m,F(i)-F('.002'),F(i)+F('.002'))
    assert lo>F('.004') if i%2 else hi<-F('.004')
    print('root',i,'mean divergence factor',float(lo),float(hi))
assert F(3,8)*F(1,10000)/3024>F('.011')/10**6
assert F(24,3024)>F(2902,10**6)
assert (F('.152')/2000+F('.018')/10**6)*10 < F('.0008')
assert F('7.27')/2000+F('21.1')/10**6 < F('.004')
print('All polynomial identities, annular margins and work estimates passed.')
# Exact comparisons for illustrative physical units, 2 kg, 110 Hz, 20 micrometres.
scale=2*2*110*F('.020') # times pi gives mN s
for i,(left,right) in zip(range(6,10),[(67,68),(73,74),(78,79),(82,83)]):
    assert (F(i)-F('.001'))*(scale*F(314159,100000))**2>left**2
    assert (F(i)+F('.001'))*(scale*F(314160,100000))**2<right**2
    u=[49,53,57,60][i-6]
    assert 400*(F(i)-F('.002'))>(u-F(1,2))**2
    assert 400*(F(i)+F('.002'))<(u+F(1,2))**2
print('Peak displacement and impulse ranges verified.')
# The cut for the last possible strength also uses the large-peak exclusion.
assert val(ff,F(1,2))==F(64615,95256)
assert val(ff,F(1,2))**2 > 2*F(479,1000)**2
assert 14*(F(479,1000)-F(21,100)) > F(15,4)
assert F(17,69)>F(49,100)**2
assert F(49,100)*F(311,100)>2*F(71,100)
print('Last-strength rational cutoff verified.')
