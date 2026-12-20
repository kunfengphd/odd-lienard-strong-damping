if not __debug__: raise RuntimeError("Run without -O")
"""Rational enclosure of the negative-contact comparison.
Only integer and Fraction operations, with certified square root and
integer-root enclosures.  Each accepted box covers a full interval in t.
"""
from fractions import Fraction as R
from math import isqrt, factorial
from functools import lru_cache
from collections import Counter


K=10**12
def down(x):
    return R(int(x*K//1),K)
def up(x):
    return -down(-x)
def sqrtlo(x):
    return R(isqrt(int(x*K*K//1)),K)
def sqrtup(x):
    return sqrtlo(x)+R(1,K)
@lru_cache(None)
def bounds(m):
    if not m: return R(0), R(0), R(1), R(1)
    a,b=K,2*K
    while a+1<b:
        c=(a+b)//2
        if c**(m+1) <= (m+1)*K**(m+1): a=c
        else: b=c
    assert R(a,K)**(m+1) <= (m+1) < R(b,K)**(m+1)
    return R(1,m+1), R(1,m),R(a,K),R(b,K)

def beta(a,k,d):
    # CS upper bound for integral w^(-a) (1-w)^(k-d) on (0,1)
    p=R(factorial(k),1)/(k+1-2*d)
    for i in range(k+1):
        assert i+1>2*a
        p/=i+1-2*a
    return sqrtup(p)

def common(m,M,r,t): # m<=actual order<=M (M=0 means no upper bound), r<= -peak <= t
    d,g,_,L=bounds(m)
    dl,gl,l,_=bounds(M)
    am,bm=2*t+R("1.8")*t*g*g, (2-R("1.8")*g*g)*r
    S=sqrtlo(2*r+2*l)
    S1=sqrtup(am+2*L)
    B=1-d/2
    f=down(S+dl*l*(R(".52")-1/S**2))
    F=up(S1+d*L*(R(".64")+g/B-B/(1+d)/S1/(S1+1)))
    assert f>=R("1.41") and F<=R("2.2")
    p=up(d*L/(2*r+2*L))
    c=min(B,down(S/F))
    E=up(d*L*(1+R(".83")*d)/f**2)
    elo=down(l*(1+R(".34")*dl)/F**2)
    e=down(dl*elo)
    # e <= eta_a <= E; elo lower for eta_a/delta
    pl=down(elo*(2-d)/(1-e))
    pa=down(1+dl*pl)
    P=up(1+3*E*c**-4*(beta(4*p-dl,0,d)/(1-3*p)-R(1,4)))
    ee=up(2*E*c**-7*beta(7*p-dl,2,d)/(1-3*p))
    ma=down(1-E*c**-3*beta(3*p-dl,0,d))
    H0=1-g/2
    y0=down(ma*H0)
    Sigma=down(bm+2*l)
    a1=up(1+(1/(1-R("1.5")*d)-1/B)/sqrtlo(Sigma))
    a2=up((1+(1/(1-R("2.5")*d)-1/B)/sqrtlo(Sigma))/(bm+(2-3*g)*l))
    a0=down(1-d*max(0,sqrtup((am+2*L*R("1.042"))/3)-1))
    hi=1-R(".694")*d
    K0=up(2*c**-7/((1-7*p)*(2-7*p)*(3-7*p)))
    ycost=up((1-dl)/l*F**2*a2*(1-e)**2)
    h2=up(R("4.5")*(1-dl)/l*F**3/Sigma**2)
    assert ma>=R(".90") and y0>=R(".88") and P<=R("1.2") and ee<R(".1")
    assert F**2*a1+g*P*L< R("2.4")**2*hi
    assert 7*P*g/f <= y0*f*a0/L
    # constant tangency
    def guard(yw,qbar,ncirc):
        Vw=down(f*yw)
        w=down(Vw*a0/L)
        k=up(t/(Vw*(1-R("1.3")*g)))
        core=up(F*a1/l)
        # Q >= lower bound; Q_F>=m Q/k. Q_F>=RHS/(1+core*k)
        lower=R(0)
        if M and r:
            lower=down(R("1.85")*Vw*(m+R(".5"))*r**M/sqrtup(r*m))
            if lower>qbar:
                return (True,0,'outside')
        if ncirc is None:
            # one power of m may be lost here, use m_lower
            rhs=down(m*w*pa/F-(P*P+3*ee)/f**2-ycost)
            comp=R(0); xi=R(0)
        else: rhs,comp,xi=ncirc
        qf=down(max(rhs/(1+core*k),m*lower/k))
        Ksq=up(K0-pa**3/3)
        if r: Ksq=min(Ksq,up(F**2*ee/(2*r)))
        curv=up((15*Ksq+2*(P**3-xi**3))/f**3+comp+h2)
        margin=down(m*qf*(w+Vw*(1-6*g)/t)-curv)
        return (margin>0,margin,'ok' if margin>0 else 'small')
    ccert=guard(y0,P/f,None)
    if not ccert[0]: return (False,ccert,('const',))
    # Moving tangency
    X=up((a1+g*P*L/f**2)/hi)
    z2=up(X*F**2)
    Z=sqrtup(z2)
    # actual z <= Z < 2.6. z^delta <= 1.06 from z<2.4
    zlo=down(y0*f**2-d*L*R("1.01")*R("1.06"))
    assert zlo>=R("1.2")**2
    N=up(d*L*R("1.06")/zlo) # upper for eta_i
    assert N < R(".06") and Z<R('2.6')
    imin=down(1-R("2.2")*N)
    Qmax=up((P-imin)/f)
    y=down(ma*(1-Qmax*t*g/(ma*f)))
    assert y>=y0 and y0>0
    w=down(y*f*a0/L)
    zeta=down(l*(1+R(".34")*dl)/z2)
    ilow=down(zeta*(2-d-R("11.4")*d*zeta))
    assert 2-d-2*R("11.4")*N>0
    imax=up(1-dl*ilow)
    bmax=up((Z+d*L*(R(".67")+g))**2+2*L)
    u=up(R("1.2")*d+R("2.305")*d/B**2)
    hhlo=down(R(".9")*(1-u+u**2/2-u**3/6)/(1+R("2.305")*d/(2*B)))
    xcost=down((1-d)/L*y*y*f*f*hhlo/(bmax+2*L))
    lead=down((w-g*(P+2*imax)/f)*(1-d)*(pl+ilow)/F)
    loss=up(3*(ee+R(".70")*N)/f**2)
    rhs=down(lead-loss+xcost-ycost)
    comp=up(3*imax*(X**2-y**2)*F*(1-dl)/l*a2)
    cert=guard(y,Qmax,(rhs,comp,imin))
    return cert[0],ccert,cert

def constants():
    # power series bounds for the elementary constants
    d,g=R(1,17),R(1,16); L=R("1.182"); B=1-d/2
    assert L**17>17
    def el(x):return sum(x**j/factorial(j) for j in range(20))
    def eu(x):return el(x)+x**20/factorial(20)/(1-x/21)
    assert eu(R(".52")*R("2.2"))<R("3.2")
    assert eu(R(".34"))<R("1.41")
    assert el(R(".64")*R("1.41"))>1+R("1.41")/B
    assert el(R(".67")*R("1.2"))>R("2.2")
    assert el(R(".694"))>2 and el(R("1.10"))>3 and el(R("2.305"))>10
    assert (1+R(".83")*d)**17>R("2.2")
    assert R("1.042")**17>2 and R("1.06")**17 > R("2.4")
    # Cauchy coefficient and jet bounds
    P=R("1.773")
    assert P**2>R(22,7)
    assert R(".94")**2<R(8,9) and R("1.885")**2<R(32,9)
    assert 1/(2-g)<R(".94")*R(".55")
    def e1(z):
        u=z*g/R(".60")
        return 2*P*((1-u)**-2-1-2*u)
    assert R("1.885")-e1(R(".55"))>R("1.84")
    assert 1/(2-g)<R("1.84")*R(".281")
    u=R(".281")*g/R(".60")
    assert R("1.885")-e1(R(".281"))>R("1.87")
    assert (4*P/R(".60"))*((1-u)**-3-1)<R("1.12")
    assert (12*P/R(".36"))*(1-u)**-4<68
    assert P*(1-u)**-2<R("1.89") and 2*P/R(".60")*(1-u)**-3<R("6.47")
    assert (4*R(".281"))**2*3*R(22,7)/4<R("1.8")**2
    z=R(".29")
    assert (1+g/2)*R(".281") < z and z*R("1.89")<R(".55")
    assert z*R("1.89")+z*z*g*R("6.47")<R(".60")
    assert z*R("1.12")/R("1.87")<R(".18") and z*z*68/R("1.87")<R("3.1")
    assert R("1.55")*(R(16,31))**2+R(".55")*R(16,31)<1
    assert (R("2.54")+R("1.65")+R(".60")+R("4.1")*g)<R("5.1")
    # Outgoing small-s estimates
    assert R(".76")**17<R(".01")
    assert 1/(B*sqrtlo(2*R(".76")))<1
    assert R(".01")/(sqrtlo(2*R(".76"))*R(".99")**2*(1-3*d/2))<R(".01")
    assert 3*R(".99")**-4/(1-5*d/2)+R(".01")-2*R(".99")<R("1.72")
    e=R(32,29)
    assert ((1+d)*e**2+e*R("1.72")/R(".76"))*(1+(1/(1-7*d/2)-1/B)/sqrtlo(2))<R("4.5")
    assert R("2.4")**2<9
    assert (R("2.4")+d*L*(R(".67")+g))**2+2*L<R("8.4")
    assert R(".9")**2*(R("8.4")+2*L)<9 and 9+2*L*R("1.042")<12
    assert 2*L/(R("1.44")+2*L)<R(".65")
    assert (R(2,3)/R(".65"))**51>3
    assert 2/(3-d)<R(".70")

def scan(m,M):
    depth=Counter()
    allz=[]
    def bisect(r,t,k):
        try: ok,ccc,mc=common(m,M,r,t)
        except AssertionError:
            if k>=12: raise
            ok=False
        if not ok or any(c[2]=='ok' and c[1]<R(1,4) for c in [ccc,mc]):
            if k>=12:
                print('bad',m,M,r,t,ccc,mc);raise AssertionError
            u=(r+t)/2
            bisect(r,u,k+1)
            bisect(u,t,k+1)
        else:
            depth[k]+=1
            for cert in (ccc,mc):
                if cert[2]=='ok':allz.append(cert[1])
    bisect(R(0),R(1),0)
    print(m,M,sum(depth.values()),max(depth),int(min(allz)*1000),flush=True)

if __name__=='__main__':
    constants()
    for m,M in [(16,16),(18,18),(20,20),(22,24),(26,30),(32,40),(42,58),(60,100),(102,200),(202,0)]:
        scan(m,M)
