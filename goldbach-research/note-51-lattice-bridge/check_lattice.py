#!/usr/bin/env python3
"""Finite audits of arithmetic and exponents in Note 51, not analytic proofs."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path

BASE = Path(__file__).resolve().parent
sha = 'd105e4839429b4922852a462e15629c37f2cb44951233699cc19b8c097a86804'
assert sha256((BASE / 'LatticeBridge-51.md').read_bytes()).hexdigest() == sha
print('PASS: reviewed source SHA-256')

@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n+1) if n % d == 0)

@lru_cache(None)
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divisors(n) if d < n)

def ram(q, n):
    return sum(d*mu(q//d) for d in divisors(q) if n % d == 0)

for h in range(1, 19):
    for k in range(1, 19):
        g, m = gcd(h, k), lcm(h, k)
        for n in range(1, 32):
            roots = [x for x in range(m) if x % h == 0 and (n-x) % k == 0]
            assert F(len(roots), m) == F(g*(n % g == 0), h*k)
            assert sum(ram(s, n) for s in divisors(g)) == g*(n % g == 0)
            if roots:
                a = roots[0]
                for sig in (-1, 1):
                    lo, hi = ((0, n) if sig == 1 else (n, 4*n))
                    brute = [x for x in range(lo+1, hi)
                             if x % h == 0 and (sig*(n-x)) % k == 0]
                    assert len(brute) == (hi-1-a)//m - (lo-a)//m
assert [x for x in range(1, 52) if not x % 6 and not (52-x) % 10] == [12, 42]
assert 2 - F(52, 30) == F(4, 15)
print('PASS: 10,044 lattice densities, Ramanujan expansions and both orientations')
for s in range(1, 27):
    r = next(a for a in range(s) if gcd(a, s) == 1)
    for d in range(1, 24):
        for p in (29, 31, 37, 41, 43):
            hits = [h for h in range(d) if not (r*p*d+h*s) % (d*s)]
            assert len(hits) == (d % s == 0)
            if hits:
                for a in range(1, 12):
                    assert not (a*(r*p*d+hits[0]*s)) % (d*s)
print('PASS: 2,990 low-resonance tests, including denominator one')

alpha, m = F(1, 60), F(1, 48)
goal = F(239, 240)
assert 1-alpha/4 == 1+alpha-m == m+F(1, 3)-1+alpha+F(13, 8) == goal
assert m+alpha+F(13, 16)+F(1, 12) == F(14, 15) < goal
assert max(1-alpha/2, m+F(15, 16), 1-m/2, 1-alpha, F(11, 12)) < goal
assert goal < F(255, 256) < 1
print('PASS: exact exponent ledger for the original cutoffs')
