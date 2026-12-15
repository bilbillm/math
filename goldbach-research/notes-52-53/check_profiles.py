#!/usr/bin/env python3
"""Finite checks for Notes 52-53. No analytic estimate is inferred from them."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError('Use Python without -O.')

BASE = Path(__file__).resolve().parent
for name, reviewed in [
    ('GcdScreen-52.md', '329c3eb4673334c686b2afe6c67d334a2c2a10080335ba1f9c6873624d3cfc0d'),
    ('ExactProfiles-53.md', '0c361573ada7d91c076918c7cc2805c65675950439e53456ceb597add253b3ff'),
]:
    assert sha256((BASE / name).read_bytes()).hexdigest() == reviewed
m = (BASE / 'Marked-31-excerpt.md').read_bytes()
excerpt = m[m.rindex(b'## 2. Two earlier'):]
assert sha256(excerpt).hexdigest() == 'a9aa246662a92d20027e67253ee48ee771330f1f307b95aa599d88f9b9cb46b0'
print('PASS: frozen 52, 53, and the verbatim marked argument in 31')

@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n+1) if n % d == 0)

@lru_cache(None)
def mu(n):
    return 1 if n == 1 else -sum(mu(d) for d in divisors(n) if d < n)

@lru_cache(None)
def phi(n):
    return sum(gcd(j, n) == 1 for j in range(n))

def qpow(n, p):
    q = 1
    while n % (q*p) == 0:
        q *= p
    return q

def profile(a, S):
    w = 1
    for p in S:
        w *= qpow(a, p)
    return w

def cell(a, b, n):
    return gcd(a, b), gcd(a, n), gcd(b, n)

assert 6*17+10*19 == 292 and cell(6,10,292) == (2,2,2)
assert cell(6,8,292) == (2,2,4)
primes = tuple(p for p in range(2, 50) if len(divisors(p)) == 2)
assert not any(6*p+8*q == 292 for p in primes for q in primes)
S = (2,3,5)
assert (profile(204,S), profile(190,S), gcd(204,190)) == (12,10,2)
print('PASS: guide examples')

# 52, (13). No t | n assumption is used.
count = 0
for s in range(1, 24):
    for t in range(1, 26):
        b = 1
        for p in primes:
            if qpow(s,p) > qpow(t,p):
                b *= qpow(s,p)
        for U in (1, 2, 9, 30, 63):
            direct = -sum(F(mu(d),lcm(d,t)) for d in range(1,U+1)
                          if lcm(d,t) % s == 0)
            via = -F(mu(b), b*t)*sum(
                F(phi(e)*mu(e),e)*sum(F(mu(j),j) for j in range(1,U//(b*e)+1)
                                       if gcd(j,b*e) == 1)
                for e in divisors(t))
            assert direct == via
            count += 1
print('PASS: signed mean factorizations', count)

# 53, (5). Verify the identity for all functions via frequency measures.
for w in range(1,21):
    for m in range(1,21):
        lhs = Counter(F(r,w*m) for r in range(w*m) if gcd(r,w*m) == 1)
        rhs = Counter()
        for d in divisors(w):
            if gcd(d,m) == 1:
                c = w//d*m
                for r in range(c):
                    if gcd(r,m) == 1:
                        rhs[F(r,c)] += mu(d)
        assert lhs == rhs
print('PASS: 400 lift measures, including denominator one')

# 53, sections 2-3. Check the simultaneous lift conditions for all residues.
count = 0
for a in range(1,13):
    for b in range(1,13):
        for s in range(1,23):
            w = lcm(gcd(a,s), gcd(b,s))
            m = s//w
            for d in divisors(w):
                if gcd(d,m) != 1:
                    continue
                ell = w//d
                g, h = gcd(a,ell), gcd(b,ell)
                t = gcd(g,h)
                K, J = ell//g, ell//h
                assert lcm(g,h) == ell and K == h//t and J == g//t
                assert gcd(ell*m,a) == g and gcd(ell*m,b) == h
                assert gcd(a//g,m) == gcd(b//h,m) == 1
                for n in range(ell):
                    hits = 0
                    for i in range(K):
                        for j in range(J):
                            ok = (a*i+b*j-n) % ell == 0
                            assert ok == ((a*i-n) % h == (b*j-n) % g == 0)
                            hits += ok
                    assert hits == (n % t == 0)
                    count += 1
print('PASS: lift uniqueness or exclusion', count)

for a in range(1,101):
    for S in ((), (2,), (2,5,7), (3,5,11)):
        v = profile(a,S)
        for u in range(1,101):
            if profile(u,S) == u:
                assert sum(mu(r//u) for r in divisors(a)
                           if r % u == 0 and profile(r,S) == r) == (u == v)
    for b in range(1,101):
        h = gcd(a,b)
        assert sum(mu(r//g) for r in divisors(h)
                   for g in divisors(r) if g == h) == 1
        for g in divisors(h):
            assert sum(mu(r//g) for r in divisors(h) if r % g == 0) == (h == g)
print('PASS: small-prime and common-divisor inversions')

a, b = F(1,150), F(1,120)
assert 1-a/4 == 1+a-b == 1-F(1,24)+a+4*b == F(599,600)
assert F(239,240)+F(7,2400) == F(799,800) > F(255,256)+F(3,2400)
assert F(1,16)-F(1,32)-b > F(1,50)
print('PASS: rational exponent ledger')
