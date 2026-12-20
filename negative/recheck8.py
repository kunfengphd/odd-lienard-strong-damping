"""Recheck the negative-branch curvature test using fixed dyadic intervals.

Run python -B negative/recheck8.py from the companion directory with Python 3.9+.
No previously computed bound is imported. Each digit k describes the next
interval of width 2**(-k). Row minima in the last column of ROWS are checked
only after all local inequalities have been recomputed. The two columns of
minima printed by this program are lower bounds rounded down to ten places.
A zero as the upper order would be ambiguous, so None denotes infinity.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled. Run without -O or -OO.")

ONE = Q(1)
GRID = 1 << 80
ROWS = (
    (16, 16, "444445555556666432", 298),
    (18, 18, "344444445532", 622),
    (20, 20, "333444432", 2107),
    (22, 24, "333344442", 558),
    (26, 30, "33333442", 1789),
    (32, 40, "33333333", 1137),
    (42, 58, "2333333", 4486),
    (60, 100, "22233", 274),
    (102, 200, "2222", 5904),
    (202, None, "2222", 17534),
)


@lru_cache(None)
def roots(x, n=2):
    """Bracket x**(1/n) on a binary grid and verify both endpoints."""
    assert isinstance(x, Q) and x > 0 and n >= 2
    w = x * GRID**n
    whole = w.numerator // w.denominator
    if n == 2:
        k = isqrt(whole)
    else:
        assert 2**n > x
        k = 2 * GRID
        while k**n > whole:
            k = ((n - 1) * k + whole // k**(n - 1)) // n
    lo, hi = Q(k, GRID), Q(k + 1, GRID)
    assert lo**n <= x < hi**n
    return lo, hi


def sqrt_low(x):
    return roots(x)[0]


def sqrt_high(x):
    return roots(x)[1]


def verify(m, n, left, right):
    """Check a full rectangle in the order and t. All operations are exact."""
    # a and b bound delta from above and below. L and U bound L from below and above.
    a = Q(1, m + 1)
    b = Q(1, n + 1) if n else Q(0)
    L = roots(Q(n + 1), n + 1)[0] if n else ONE
    U = roots(Q(m + 1), m + 1)[1]
    g = ONE / m
    B = 1 - a / 2
    speed2 = (2 + Q(9, 5) * g*g) * right
    b2 = (2 - Q(9, 5) * g*g) * left
    S = sqrt_low(2*left + 2*L)
    S1 = sqrt_high(speed2 + 2*U)
    f = S + b*L*(Q(".52") - 1/S**2)
    F = S1 + a*U*(Q(".64") + g/B - B/(1+a)/S1/(S1+1))
    assert Q("1.41") < f < F < Q("2.2")

    # The upper bound on p uses monotonicity of L/(2t+2L).
    p = a*U / (2*left + 2*U)
    c = min(B, S/F)
    e0 = L*(1 + b*Q(".34"))/F**2
    eU = a*U*(1 + a*Q(".83"))/f**2
    eL = b*e0
    assert 0 <= eL < eU < 1 and 0 < c <= 1 and 7*p < 1

    def cs(t, j):
        z = t*p - b
        assert z < ONE/2
        denominator = (j+1-2*a)*prod(h-2*z for h in range(1, j+2))
        return sqrt_high(factorial(j)/denominator)

    # Lower bound on M/F. Then enclose (FP_a-1)/delta, FP_a, F^2 e_a, F^3 K_a.
    M0 = 1 - eU/c**3*cs(3, 0)
    pl = (2-a)*e0/(1-eL)
    plow = 1 + b*pl
    pu = 1 + 3*eU/c**4*(cs(4, 0)/(1-3*p) - ONE/4)
    ee = 2*eU/c**7*cs(7, 2)/(1-3*p)
    ka = 2/c**7/prod(i-7*p for i in (1, 2, 3)) - plow**3/3
    if left:
        ka = min(ka, ee*F*F/(2*left))
    assert 0 <= ka and 1 <= plow <= pu <= Q("1.2") and ee < ONE/10
    Y = M0*(1-g/2)
    assert M0 >= Q(".90") and Y >= Q(".88")
    sig = b2 + 2*L

    def cal_h(j):
        return 1 + ((1-(j+ONE/2)*a)**-1 - B**-1)/sqrt_low(sig)

    # Bound h(Y_0)/m, |h'(Y_0)| and h''(Y_0).
    hL = (1-a*max(0, sqrt_high((speed2+Q("2.084")*U)/3)-1))/U
    hU = cal_h(1)/L
    h1 = (1-b)/L*cal_h(2)/(b2+(2-3*g)*L)
    h2 = (1-b)/L*Q(9, 2)/sig**2
    ycost = h1*F**2*(1-eL)**2
    hh = 1-Q(".694")*a
    assert f*Y*hL >= 7*g*pu/f > 0
    assert g*pu*U + F**2*cal_h(1) < Q("2.4")**2*hh

    # X bounds X_*. N bounds eta_i. The numerator for inv0 is evaluated
    # at the upper surrogate Z for z, which is guaranteed to exceed 1.41.
    X = (cal_h(1) + g*U*pu/f**2)/hh
    Z2 = X*F**2
    Z = sqrt_high(Z2)
    zi = Y*f**2-Q("1.01")*Q("1.06")*a*U
    assert zi > Q("1.2")**2 and Q("1.41")**2 < Z2 and Z < Q("2.6")
    N = Q("1.06")*a*U/zi
    assert N < Q(".06") and 2-a-2*Q("11.4")*N > 0
    inv0 = (1+Q(".34")*b)*L/Z2
    assert a*inv0 <= N
    il = inv0*(2-a-Q("11.4")*a*inv0)
    xiL = 1-Q("2.2")*N
    xiU = 1-b*il
    assert 0 < xiL < xiU <= 1 and il > 0
    hu = Q("1.2")*a + Q("2.305")*a/B**2
    hD = Q(".9")*(1-hu+hu**2/2-hu**3/6)/(1+Q("2.305")*a/(2*B))
    bs = (Z + a*U*(Q(".67")+g))**2 + 2*U
    h1i = (1-a)/U*hD/(bs+2*U)
    assert h1i > 0

    def margin(moving):
        xi = xiL if moving else Q(0)
        qcap = (pu-xi)/f
        y = M0-qcap*right*g/f if moving else Y
        assert X > y >= Y > 0
        v = f*y
        w = hL*v
        k = right/(v*(1-Q("1.3")*g))
        # First exclude a putative tangency if the two bounds on Q conflict.
        qmin = Q(0)
        if n and left:
            qmin = Q("1.85")*v*(m+ONE/2)*left**n/sqrt_high(left*m)
        if qmin > qcap:
            return "excluded", qmin-qcap
        if moving:
            assert w > g*(pu+2*xiU)/f
            lead = (w-g*(pu+2*xiU)/f)*(1-a)*(pl+il)/F
            R = lead - 3*(ee+Q(".70")*N)/f**2 + h1i*v*v - ycost
        else:
            R = m*w*plow/F - (pu**2+3*ee)/f**2 - ycost
        qf = max(m*qmin/k, R/(1+F*hU*k))
        C = (2*(pu**3-xi**3) + 15*ka)/f**3 + F**3*h2
        if moving:
            C += 3*xiU*(X**2-y**2)*F*h1
        assert k > 0 and C > 0 and qf > 0 and w > 0
        return "curvature", m*(w+(1-6*g)*v/right)*qf - C

    return margin(False), margin(True)


def check_averages():
    # Exact means of u^k[-log(1-u)]^j and of u^k H^j.
    def moment(k, j):
        return sum((-1)**i*comb(k, i)*Q(factorial(j), (1+i)**(j+1))
                   for i in range(k+1))

    def h(k, j):
        return sum(Q(1, 16)**(j-i)*comb(j, i)*moment(k, i)
                   for i in range(j+1))

    c1 = (h(0, 2)-2*h(1, 1)+h(2, 0))/2 + 2*(h(1, 2)-h(2, 1)) + 5*h(2, 2)
    c2 = 4*(h(1, 1)-h(2, 0)) + 6*h(2, 1)
    assert c1 == Q(153947, 13824) < Q("11.4")
    assert c2 == Q(67, 12) < Q("5.59")
    assert Q(9, 10)*Q(16, 17) > Q(".84")
    assert Q(16, 9)*17 < Q(10, 9)**34
    assert Q(16, 3) > Q(33, 16)**2/17 + 2*(1+Q(10, 9))
    print("Incoming coefficients", c1, c2)


def floor_string(x, places=10):
    integer, fraction = divmod(x*10**places//1, 10**places)
    return f"{integer}.{fraction:0{places}d}"


def main():
    check_averages()
    previous = 14
    count = 0
    rejected = []
    minima = []
    print("Orders | leaves | constant bound | moving bound and its interval")
    for m, n, depths, gap in ROWS:
        assert m == previous+2 and m % 2 == 0
        assert n is None or (m <= n and n % 2 == 0)
        previous = n
        left = Q(0)
        curv = [[], []]
        for j in depths:
            count += 1
            right = left + Q(1, 2**int(j))
            assert (left/(right-left)).denominator == 1 and right <= 1
            for i, (test, score) in enumerate(verify(m, n, left, right)):
                assert score > 0, (m, n, left, right, i)
                if test == "excluded":
                    assert i == 1
                    rejected.append((m, n, left, right, score))
                else:
                    assert test == "curvature"
                    curv[i].append((score, left, right))
            left = right
        assert left == 1
        lower_c = min(curv[0])[0]
        lower_m, l, r = min(curv[1])
        lower = min(lower_c, lower_m)
        assert lower*1000//1 == gap
        minima.append(lower)
        print(f"{m}-{n or 'inf'} | {len(depths)} | {floor_string(lower_c)} | "
              f"{floor_string(lower_m)} [{l}, {r}]")
    assert count == 84 and previous is None and len(rejected) == 4
    for m, n, l, r, score in rejected:
        print(f"Excluded moving comparison {m}-{n} [{l}, {r}] by {floor_string(score)}")
    print(f"Verified {count} constant and {count-len(rejected)} moving curvature tests.")
    print("Smallest certified margin", floor_string(min(minima)))


if __name__ == "__main__":
    main()

