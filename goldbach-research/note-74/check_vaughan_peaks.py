"""Finite exact checks for VaughanPeaks-74. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, lcm
from pathlib import Path


if not __debug__:
    raise SystemExit("Run Python without -O: assertions must be enabled.")

EXPECTED = "3139944f0bfa006a7e059ed9b6222bea4bce678a5c52b733d6493829e24a5654"
assert sha256(Path(__file__).with_name("VaughanPeaks-74.md").read_bytes()).hexdigest() == EXPECTED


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


# §3: test all divisor coefficients of the averaging map independently.
# m = (u/f) k; u squarefree, (u,k)=1; (nu,k)=b. The test applies to
# j and js alike and does not require numerical logarithms.
regroup = 0
for u in range(3, 84, 2):
    if not mu(u):
        continue
    r = 173
    for nu in (1, 2):
        q = nu*u*r
        for U in (u, u+1, 2*u-1):
            assert u <= U < 2*u and r > U
            coeffs = {}
            for f in range(1, u+1):
                if u % f != 0:
                    continue
                for k in range(1, U*f//u+1):
                    if gcd(k, u) != 1:
                        continue
                    b = gcd(nu, k)
                    v = nu//b*f*r
                    mult = -mu(u)*mu(f)*mu(k)*Fraction(b, k)
                    coeffs[v] = coeffs.get(v, 0) + mult
            assert coeffs[nu*r] == -mu(u)
            for j in (1, 2, 3, 6, 7, 15, 30, u, r, 2*r, 3*r, r*u, 2*r*u):
                direct = sum(Fraction(-mu(m)*gcd(q, m*j), m)
                             for m in range(1, U+1))
                assert direct == sum(w*gcd(v, j) for v, w in coeffs.items())
                regroup += 1


def powers(D):
    for p in range(2, D+1):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        s = p
        while s <= D:
            yield p, s
            s *= p


# §4: decompose the finite gcd sums with symbolic logs replaced
# by log p -> p and their additive extension. Test the r^2 boundary
# from below, and both odd and doubled denominators.
@lru_cache(maxsize=None)
def ell(j):
    return sum(p for p, s in powers(j) if j % s == 0)


@lru_cache(maxsize=None)
def A(v, D, order=0, odd=False):
    return sum((Fraction(mu(j)*gcd(v, j)*ell(j)**order, j)
                for j in range(1, D+1) if not odd or j % 2), Fraction(0))


split = 0
for r in (3, 5, 7, 11, 13):
    for nu in (1, 2):
        v = nu*r
        for D in sorted(set((1, 2, r-1, r, r+1, 2*r, 3*r-1,
                             (r*r)//2, r*r-1))):
            assert D < r*r
            z = Fraction(r-1, r)
            assert A(v, D) == A(nu, D)-z*A(nu, D//r)
            assert A(v, D, 1) == A(nu, D, 1)-z*(r*A(nu, D//r)+A(nu, D//r, 1))
            assert A(r, D, odd=True) == A(1, D, odd=True)-z*A(1, D//r, odd=True)
            for p, s in powers(D):
                actual = sum(Fraction(mu(j)*gcd(v, j*s), j)
                             for j in range(1, D+1))
                expected = A(v, D)
                if p == r:
                    expected += (r-1)*sum(Fraction(mu(j)*gcd(nu, j), j)
                                          for j in range(1, D+1) if j % r)
                if p == 2 and nu == 2:
                    expected += A(r, D, odd=True)
                assert actual == expected == gcd(v, s)*A(v//gcd(v, s), D)
                split += 1


# §5: exact integer-coordinate versions of the negative strip and
# mixed lengths. For two negative cells count midpoint differences
# at least h+1/2; compare with the lattice triangle formula.
geometry = 0
for d in range(1, 73):
    for h0 in range(1, d+1):
        b = d-h0
        count = sum(abs(x-y) > h0 for x in range(-d, 0) for y in range(-d, 0))
        assert count == b*(b-1)
        for x in (0, 1, h0//2, h0, h0+1, d+1):
            assert sum(x-y > h0 for y in range(-d, 0)) == b+min(x, h0)
            geometry += 1


# Log-window powers and moment transition.
F = Fraction(127, 256)
D0 = (F-Fraction(1, 3))/2
a0 = D0+Fraction(1, 16)
rho = Fraction(5, 3)-a0
assert D0 == Fraction(125, 1536)
assert Fraction(1, 24)-(Fraction(5, 48)-D0) == Fraction(29, 1536)
assert (F-Fraction(1, 4))/2 < 2*D0
assert 1+Fraction(2, 3)+a0-2*F == Fraction(419, 512)
assert rho == Fraction(2339, 1536)
assert 2*rho-1+2*a0 == Fraction(7, 3)
assert 4*rho-1+2*a0 == Fraction(1377, 256)
for p in (2, 3, Fraction(134, 35), 4, 10):
    diff = p*rho-1+2*a0-Fraction(3, 2)*(p-2)-Fraction(19, 8)
    assert diff == Fraction(35*p-134, 1536)
    assert (diff >= 0) == (p >= Fraction(134, 35))
print("PASS:", regroup, "groupings;", split, "prime-power terms;",
      geometry, "strip tests; power balances")
