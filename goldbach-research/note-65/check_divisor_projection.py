"""Finite exact checks for DivisorProjection-65. No analytic estimates are proved."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path


EXPECTED = "692ace5a107330c81b0bd01f29f0d8c0da30cfeca7f6e4de4fae1df073820897"
assert sha256(Path(__file__).with_name("DivisorProjection-65.md").read_bytes()).hexdigest() == EXPECTED


def check_mobius(limit=384):
    divs = {a: [d for d in range(1, a+1) if a % d == 0] for a in range(1, limit+1)}
    mu = {1: 1}
    for a in range(2, limit+1):
        mu[a] = -sum(mu[d] for d in divs[a] if d < a)
    total = 0
    for ell in divs:
        c = Counter()
        for g in divs[ell]:
            for h in divs[ell]:
                if lcm(g, h) != ell:
                    continue
                for d in divs[g]:
                    for e in divs[h]:
                        c[d, e] += mu[g//d]*mu[h//e]
        for d in divs[ell]:
            for e in divs[ell]:
                assert c[d, e] == (d == e)*mu[ell//d]
                total += 1
    print("Exact gcd/lcm coefficients (19):", total)


def check_lifts():
    total = 0
    for g in range(1, 37):
        for s in range(1, 49):
            for a in range(s):
                if gcd(a, s) != 1:
                    continue
                for j in range(g):
                    q = g*s//gcd(a+s*j, g*s)
                    assert q//gcd(q, g) == s
                    assert Fraction(gcd(q, g), g*q) == Fraction(1, g*s)
                    total += 1
    print("Preimages of reduced fractions in (7):", total)


def check_projection():
    total = 0
    # Include zero and negative modes: the residual need not be analytic.
    for g in range(1, 25):
        for h in range(1, 25):
            ell = lcm(g, h)
            for n in range(0, 181, ell):
                for m in range(-200, 201, g):
                    # Move the left end onto the grid g Z.
                    i = (m//g)*g
                    assert ((n-i) % h == 0) == (i % ell == 0 and (n-i) % ell == 0)
                    total += 1
    print("Frequency projection for targets divisible by the lcm:", total)


def check_denominator_pairs():
    total = 0
    for s in range(1, 33):
        for q in range(1, 33):
            mult = Counter((a*q-b*s) % (s*q) for a in range(s) if gcd(a, s) == 1
                           for b in range(q) if gcd(b, q) == 1)
            d = gcd(s, q)
            for k, count in mult.items():
                assert k % d == 0 and count <= d
                if k == 0:
                    assert s == q
                total += 1
    print("Distinct residue differences and multiplicities for (12):", total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assert.")
    check_mobius()
    check_lifts()
    check_projection()
    check_denominator_pairs()
    assert Fraction(19, 8)-Fraction(7, 3) == Fraction(1, 24)
