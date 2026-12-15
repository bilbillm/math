"""Finite exact checks for VaughanTransfer-70. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path


EXPECTED = "9a15b1be4d1d872eeaa2e2f57723b278844aa3aad16936c93e9506a24e493b7e"
assert sha256(Path(__file__).with_name("VaughanTransfer-70.md").read_bytes()).hexdigest() == EXPECTED


@lru_cache(maxsize=None)
def c(q, m):
    # Independent integer Ramanujan sums by subtracting smaller grids.
    return q*int(m%q == 0) - sum(c(d, m) for d in range(1, q) if q%d == 0)


@lru_cache(maxsize=None)
def divisors(m):
    return tuple(d for d in range(1, m+1) if not m%d)


def mu(m):
    return c(m, 1)


@lru_cache(maxsize=None)
def formal_lambda(m):
    # Give log p the arbitrary integer value p for the identity check.
    if m == 1:
        return 0
    p = divisors(m)[1]
    while m%p == 0:
        m //= p
    return p if m == 1 else 0


@lru_cache(maxsize=None)
def formal_log(m):
    return sum(formal_lambda(d) for d in divisors(m))


def check_identity():
    count = 0
    for m in range(1, 361):
        for D in range(1, 15):
            lhs = sum(mu(r)*formal_lambda(s)
                      for r in divisors(m) if r>D
                      for s in divisors(m//r) if s>D)
            rhs = formal_lambda(m)*int(m>D)
            for r in divisors(m):
                if r <= D:
                    rhs -= mu(r)*formal_log(m//r)
                    rhs += mu(r)*sum(formal_lambda(s)
                                     for s in divisors(m//r) if s<=D)
            assert lhs == rhs
            count += 1
    print("strict Vaughan identity:", count)


def check_grids():
    count = 0
    for G in range(1, 11):
        for F in range(G, 60, 5):
            xi = {f: ((7*f+1)%13 - 6) for f in range(G, F+1, G)}
            z = {s: sum((Fraction(x, f) for f, x in xi.items() if not f%s), Fraction())
                 for s in range(1, F+1)}
            for m in range(1, 121):
                assert sum(x for f, x in xi.items() if m%f == 0) == sum(
                    y*c(s, m) for s, y in z.items())
                count += 1
    print("integer wave / complete grid coefficients:", count)


def check_distances():
    count = 0
    for q in range(1, 41):
        for s in range(1, 41):
            L = lcm(q, s)
            freq = [0]*L
            for t in range(q):
                for v in range(s):
                    freq[(t*(L//q)-v*(L//s))%L] += 1
            assert freq == [gcd(q, s)] * L
            count += q*s
    print("two-grid differences with multiplicity:", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assert.")
    check_identity()
    check_grids()
    check_distances()
