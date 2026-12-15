"""Finite exact checks for MixedCrossover-75. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path


if not __debug__:
    raise SystemExit("Run Python without -O: assertions must be enabled.")

EXPECTED = "58dfa30b46302a793dace9e177507738cec4b7bf2b11e42d284dfed8d844559f"
assert sha256(Path(__file__).with_name("MixedCrossover-75.md").read_bytes()).hexdigest() == EXPECTED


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


def divs(k):
    return [d for d in range(1, k+1) if k%d == 0]


def mob(t, b=1):
    return sum((Fraction(mu(j), j) for j in range(1, int(t)+1) if gcd(j, b)==1), Fraction())


def raw_a(t, nu, b):
    # a_{nu,b}(t) without its square-root prefactor.
    return b*sum((Fraction(mu(j), j) for j in range(1, int(t)+1)
                  if gcd(j, nu)==b), Fraction())


groups = local = shifts = 0
for P in range(3, 76, 2):
    if not mu(P):
        continue
    for nu in (1, 2):
        q = nu*P
        for U in range(1, 92, 3):
            # Compare (15) with the grouped m=(P/f)j representation,
            # retaining (j,P)=1. Match coefficients for every formal G_v.
            lhs, rhs = {}, {}
            for m in range(1, U+1):
                v = q//gcd(q, m)
                lhs[v] = lhs.get(v, 0)-Fraction(mu(m)*gcd(q,m), m)
            for f in divs(P):
                for b in divs(nu):
                    v = f*nu//b
                    z = sum((Fraction(mu(j), j) for j in range(1, U*f//P+1)
                             if gcd(j,P)==1 and gcd(j,nu)==b), Fraction())
                    rhs[v] = rhs.get(v, 0)-mu(P//f)*b*z
                    assert mu(f)*mu(P//f)==mu(P)
            assert all(lhs.get(v, 0)==rhs.get(v, 0) for v in set(lhs)|set(rhs))
            groups += 1

        for D in range(1, 84, 3):
            for v in divs(q):
                # Exact totient expansion of A'_v preceding (18).
                A = sum(Fraction(mu(j)*gcd(j,v), j) for j in range(1,D+1))
                unfold = sum(Fraction(mu(k)*sum(gcd(r,k)==1 for r in range(1,k+1)), k)
                             *mob(D//k,k) for k in divs(v))
                assert A==unfold
                for p in divs(v):
                    if p<2 or len(divs(p))!=2:
                        continue
                    assert all(gcd(v, j*p**i)==p*gcd(v//p, j)
                               for j in range(1,D+1) for i in (1,2,3))
                local += 1

for j in range(1, 309):
    assert raw_a(j,1,1)==mob(j)
    assert raw_a(j,2,1)==mob(j,2)
    assert raw_a(j,2,2)==-mob(j//2,2)
    assert mob(j)+mob(j//2,2)/2==mob(j,2)
    # Remove the common square root at a left/right jump. At odd
    # squarefree j, multiplying the tau_1 difference by j gives mu(j).
    if j%2 and mu(j):
        left,right = Fraction(2*j-1,2),Fraction(2*j+1,2)
        assert j*(mob(right)-mob(left))==mu(j)
        assert mob(right/2,2)==mob(left/2,2)
        shifts += 1

u = Fraction(1,16)
d = (Fraction(127,256)-Fraction(1,3))/2
rho = Fraction(5,3)-u-d/2
rv = rho-d/2
assert d==Fraction(125,1536)
assert rho==Fraction(1601,1024)
assert rv==Fraction(2339,1536)
assert u+d/2 < Fraction(1,8)-Fraction(1,100)
assert (Fraction(19,8)+1-2*u-3)/(rho-Fraction(3,2))==Fraction(256,65)
assert 4*rho-1+2*u==4*rv-1+2*(u+d)==Fraction(1377,256)
assert Fraction(134,35)<Fraction(256,65)<4
print(f"PASS: {groups} formal groupings, {local} gcd expansions, {shifts} odd jumps.")
print("PASS: parity factors, moment powers and crossover.")
