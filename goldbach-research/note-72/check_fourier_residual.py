"""Finite exact checks for FourierResidual-72. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, lcm
from pathlib import Path


if not __debug__:
    raise SystemExit("Run Python without -O: assertions must be enabled.")

EXPECTED = "05427dd1be7090bb0f5b0083afe145f5078476ca35ea07067d95537dc6d289f9"
assert sha256(Path(__file__).with_name("FourierResidual-72.md").read_bytes()).hexdigest() == EXPECTED


@lru_cache(maxsize=None)
def mu_over_phi(n):
    z = Fraction(1)
    p = 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return Fraction(0)
            z *= Fraction(-1, p-1)
        p += 1
    return z if n == 1 else z * Fraction(-1, n-1)


def h(q, a):
    return mu_over_phi(q//gcd(q, a))


@lru_cache(maxsize=None)
def c(q, m):
    # Independent integer Ramanujan sums by subtracting smaller grids.
    return q*int(m%q == 0) - sum(c(d, m) for d in range(1, q) if q%d == 0)


def mu(d):
    return c(d, 1)


# Eq. (22), divisor/lcm regrouping, including nonsquarefree g.
regroup = 0
for g in range(1, 51):
    for U in range(1, 33):
        left = sum(Fraction(mu(d), lcm(g, d)) for d in range(1, U+1))
        right = sum(Fraction(c(r, 0), g) *
                    sum(Fraction(mu(d), d) for d in range(r, U+1, r))
                    for r in range(1, g+1) if g % r == 0)
        assert left == right
        regroup += 1


# Eq. (23), purely formal regrouping of tails using the postulated
# complete values (21). Replace each log p by its prime p in finite
# logarithms only, to check the algebra without rounding or real logs.
def ell(n):
    z = 0
    p = 2
    while n > 1:
        if n % p == 0:
            z += p
            n //= p
        else:
            p += 1
    return z


def lam(n):
    return sum(mu(n//d)*ell(d) for d in range(1, n+1) if n % d == 0)


@lru_cache(maxsize=None)
def P(w, l, D):
    return -l*mu_over_phi(w) - sum(Fraction(mu(r)*ell(r)**l, r)
                                   for r in range(w, D+1, w))


tails = 0
for q in range(1, 27):
    for a in range(1, 14):
        w = q//gcd(q, a)
        for D in range(1, 10):
            second = sum(Fraction(mu(r)*lam(s), r*s)
                         for r in range(1, D+1) for s in range(1, D+1)
                         if (a*r*s) % q == 0)
            for m in (1, 6, 17):
                left = h(q, a) + second - sum(
                    Fraction(mu(r)*(ell(m) - ell(a*r)), r)
                    for r in range(1, D+1) if a*r % q == 0)
                right = ((ell(m) - ell(a))*P(w, 0, D) - P(w, 1, D) -
                         sum(Fraction(lam(s), s)*P(w//gcd(w, s), 0, D)
                             for s in range(1, D+1)))
                assert left == right
                tails += 1


# N=t^6. The spacing lower bound 1/(q r) dominates the sum
# of the two radii and twice the radius against every r<=N^(1/2).
spacing = 0
for t in range(2, 42):
    for q in range(1, t+1):
        for r in range(1, t+1):
            assert Fraction(1, q*r) > Fraction(1, q*t**5) + Fraction(1, r*t**5)
            spacing += 1
        assert Fraction(1, q*t**3) > Fraction(2, q*t**5)


assert (Fraction(127, 256)-Fraction(1, 3))/2 == Fraction(125, 1536)
for k, target in enumerate((Fraction(77, 48), Fraction(1601, 1024), Fraction(2339, 1536))):
    assert Fraction(5, 3)-Fraction(1, 16)-k*Fraction(125, 3072) == target > Fraction(3, 2)

print("PASS:", regroup, "regroupings;", tails, "tail identities;", spacing, "spacing inequalities; 3 exponents")
