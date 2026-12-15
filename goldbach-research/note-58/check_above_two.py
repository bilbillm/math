"""Note 58: finite identities and numerical illustrations, not a proof."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import comb, gamma, pi, prod
from pathlib import Path

source = Path(__file__).with_name("AboveTwo-58.md")
assert sha256(source.read_bytes()).hexdigest() == (
    "6f675cc524325d1fc35f822372d6b292cc0c949e74bb445e67bfacd5c16c5e98"
)


def coefficients():
    # f=1-cos.  The constant and first cosine in f^k determine the
    # constant term in f^(k+1), and the nearly resonant coefficient.
    a = {0:F(1)}
    for k in range(1, 25):
        a = {j:a.get(j, F(0))-(a.get(j+1, F(0))+a.get(j-1, F(0)))/2
             for j in range(-k, k+1)}
        assert a[0]*2**k == comb(2*k, k)
        assert (a[0]-a[1])*2**(k+1) == comb(2*k+2, k+1)
        assert a[-1] == a[1] < 0
        t = k+1
        assert comb(2*t,t)-2*comb(2*k,k) == F(2*k,t)*comb(2*k,k) > k
    print("Exact Fourier identities through order", 2*(k+1))


def terms(g):
    return {prod(a):(-1)**k for k in range(len(g)+1)
            for a in combinations(g, k)}


def b(d, x, strict=False):
    return sum(w for a,w in d.items() if a < x or (not strict and a == x))


def lifts():
    pairs = endpoints = 0
    p = 1000003
    assert all(p % j for j in range(2, 1001))
    for k in range(1, 6):
        for g in combinations([2,3,5,7,11], k):
            d, dp, m, sign = terms(g), terms(g+(p,)), prod(g), (-1)**k
            for a in d:
                for x in [F(a),F(2*a+1,2)]:
                    assert b(d,m/x) == -sign*b(d,x,True)
                    assert b(d,m/x,True) == -sign*b(d,x)
                    endpoints += 2
            for h in [F(1,10), F(1,2), F(1), F(3,2), F(5), F(10), F(p*p)]:
                # x is the exponential of a log coordinate. Split at
                # every possible jump. Each nonzero original piece gets
                # a disjoint opposite-sign translate of equal log length.
                old = lambda x: b(d,x)+sign*b(d,x/h)
                new = lambda x: b(dp,x)+sign*b(dp,x/h)
                cuts = sorted({F(a)*w for a in dp for w in (1,h)})
                for l,r in zip(cuts, cuts[1:]):
                    for x in [l,(l+r)/2]:
                        assert not old(x) or not old(x/p)
                        assert new(x) == old(x)-old(x/p)
                        if old(x):
                            assert new(x*p) == -old(x)
                        pairs += 1
    print("Closed/open divisor comparisons:", endpoints)
    print("Signed translation checks:", pairs)


def crossover():
    # Floating-point illustration only. Uniqueness is proved in Section 1.
    gap = lambda s: gamma(1+s)/gamma(1+s/2)**2-2**(s/2)-s/2+1
    l, u = 2.1, 3.2
    assert gap(l) < 0 < gap(u)
    for _ in range(48):
        m = (l+u)/2
        if gap(m) < 0:
            l = m
        else:
            u = m
    assert 2.78632 < l < u < 2.78633
    print("Approximate crossing:", round((l+u)/2, 10))
    print("Approximate third-moment exponent:", round(32/(3*pi)-3, 10))


if __name__ == "__main__":
    coefficients()
    lifts()
    crossover()
    print("PASS")
