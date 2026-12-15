"""Finite exact checks for PeakSpectrum-73. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, lcm
from pathlib import Path


if not __debug__:
    raise SystemExit("Run Python without -O: assertions must be enabled.")

EXPECTED = "ce97619d38166291356ca28aef0c2a300b0183cf0cbe47230e4439b8092a5258"
assert sha256(Path(__file__).with_name("PeakSpectrum-73.md").read_bytes()).hexdigest() == EXPECTED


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


# Exact full periods underlying (7), including q not squarefree.
periods = 0
for q in range(1, 51):
    for d in range(1, 41):
        assert sum(h(q, k*d) for k in range(1, q+1)) == q*int(d % q == 0)
        periods += 1


# Eq. (11) and §4: both parity shifts and the resulting factor 1/2.
def m(q, U):
    return sum((Fraction(mu(d), d) for d in range(q, U+1, q)), Fraction(0))


def omit(q, U):
    return sum((Fraction(mu(d), d) for d in range(1, U+1)
                if gcd(q, d) == 1), Fraction(0))


aliases = 0
for q in range(1, 100, 2):
    if mu(q) == 0:
        continue
    for U in range(1, 136):
        left = q*(m(q, U)**2 + 2*m(2*q, U)**2)
        right = (omit(q, U//q)**2 + Fraction(1, 2)*omit(2*q, U//(2*q))**2)/q
        assert left == right
        if q <= U < 2*q:
            assert left == Fraction(1, q)
        aliases += 1


# Classify residues mod p^2 and weight them by the local phi(q)/q.
local = 0
for p in range(3, 142, 2):
    if any(p%d == 0 for d in range(2, isqrt(p)+1)):
        continue
    w0 = sum(1 for a in range(p*p) if a % p != 0)
    w1 = sum(Fraction(p-1, p) for a in range(1, p*p) if a % p == 0)
    assert (w0+w1)/p**2 == 1-Fraction(2, p*p)+Fraction(1, p**3)
    assert w1/(w0+w1) == Fraction(p-1, p*p+p-1)
    local += 1


# Integrated power balances: endpoint strictness, even second,
# additive fourth and the separation from the previous upper power.
rho = Fraction(77, 48)
def inside(p):
    return p*rho-Fraction(7, 8)


def outside(p):
    return Fraction(3, 2)*(p-2)+Fraction(19, 8)


assert inside(2) == Fraction(7, 3)
assert outside(2)-inside(2) == Fraction(1, 24)
assert inside(4) == Fraction(133, 24)
for p in [Fraction(i, 10) for i in range(20, 81)]:
    assert inside(p)-outside(p) == 5*p/48-Fraction(1, 4)
    assert (inside(p) > outside(p)) == (p > Fraction(12, 5))
    assert inside(p)-(3*p/2-Fraction(37, 48)) == 5*(p-1)/48

print("PASS:", periods, "periods;", aliases, "parity identities;", local,
      "local factors; 61 rational moment checks")
