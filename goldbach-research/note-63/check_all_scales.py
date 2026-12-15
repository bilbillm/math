"""Small, exact checks for Note 63. Not a proof of its analytic bounds."""
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
from pathlib import Path

EXPECTED = "2b2ff9226cf0db4402a4c9a1c4780bfd9357b772f5e649c64b83dd21712d9096"
assert sha256(Path(__file__).with_name("AllScales-63.md").read_bytes()).hexdigest() == EXPECTED


def dist(v, m):
    """Numerator of the torus distance from v/m to zero."""
    return min(v % m, -v % m)


def reduced(s):
    return [r for r in range(s) if gcd(r, s) == 1]


def check_neighbors():
    # Delta = 1/h. The two intervals meet exactly when
    # dist(rt-r's,st)/(st) <= (s^2+t^2)/(h s^2 t^2).
    cases = 0
    hits = 0
    for s in range(2, 65):
        for t in range(1, s):
            vals = [dist(r*t-b*s, s*t) for r in reduced(s) for b in reduced(t)]
            assert all(u and u % gcd(s, t) == 0 for u in vals)
            for h in (8, 13, 32, 64):
                m = sum(h*u*s*t <= s*s+t*t for u in vals)
                assert h*t*m <= 4*s  # no additive 1
                cases += 1
                hits += m
    print("Different-denominator overlap counts:", cases, "cases;", hits, "pairs")


def check_survivors():
    cases = 0
    for n in (3, 9, 18, 30):
        fracs = [(r, s) for s in range(1, n+1) for r in reduced(s)]
        for h in (8, 13, 64):
            for y in range(1, 46):
                for x in reduced(y):
                    covered = any(h*s*dist(x*s-r*y, s*y) <= y for r, s in fracs)
                    survives = all(h*s*dist(x*s, y) > y for s in range(1, n+1))
                    assert covered != survives
                    cases += 1
    print("Closed union vs strict Diophantine complement:", cases, "cases")


def check_vaughan():
    # Check each coefficient of log p separately. log(l) has coefficient v_p(l);
    # Lambda(l) has coefficient one only for positive powers of p.
    limit = 192
    divs = {l: [d for d in range(1, l+1) if l % d == 0] for l in range(1, limit+1)}
    mu = {1: 1}
    for l in range(2, limit+1):
        mu[l] = -sum(mu[t] for t in divs[l] if t != l)
    cases = 0
    for p in (m for m in divs if len(divs[m]) == 2):
        vp = {}
        lam = {}
        for l in divs:
            x, k = l, 0
            while x % p == 0:
                x //= p
                k += 1
            vp[l] = k
            lam[l] = int(k > 0 and x == 1)
        for l in range(p, limit+1, p):
            conv = [(i, j, mu[i]*lam[j]) for i in divs[l] for j in divs[l//i]]
            for d in range(0, 21):
                left = sum(v for i, j, v in conv if i > d and j > d)
                right = lam[l]*(l > d) - sum(mu[i]*vp[l//i] for i in divs[l] if i <= d)
                right += sum(v for i, j, v in conv if i <= d and j <= d)
                assert left == right
                cases += 1
    print("Vaughan identity, formal prime-log coefficients:", cases, "cases")


def check_margins():
    cap = F(127, 256)
    width = F(1, 2) + F(1, 512)
    assert cap + width == 1 - F(1, 512)
    assert 2*cap < 1 - F(1, 512)
    assert 1 - F(1, 1024) < 1 - F(1, 2048)
    print("Auxiliary width and substitution exponents: OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assert.")
    check_neighbors()
    check_survivors()
    check_vaughan()
    check_margins()
