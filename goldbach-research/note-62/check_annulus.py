"""Exact small arithmetic checks for Note 62. Not an analytic proof."""
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path

assert sha256(Path(__file__).with_name("Annulus-62.md").read_bytes()).hexdigest() == "8c64eaed6d1f7be8390164a10a36cde35bdf87f37ca75940f0226bb3c3bc5d9d"

def divisors(s):
    return [d for d in range(1, s+1) if s % d == 0]

spacing = pairs = splits = margins = 0
for v in range(1, 33):
    F = 100
    points = sorted(Q(a, f) for f in range(v, F+1, v)
                    for a in range(f) if gcd(a, f) == 1)
    for a, b in zip(points, points[1:] + [1+points[0]]):
        assert b-a >= Q(v, F**2)
        spacing += 1
for s in range(1, 101):
    ds = divisors(s)
    for k in ds:
        q = s // k
        for m in ds:
            assert (s//m) % (k//gcd(k, m)) == 0
            assert q % (m//gcd(m, k)) == 0
            for r in ds:
                d = gcd(m, r)
                assert lcm(m, r) <= q*gcd(m, k)*gcd(r, k)
                assert lcm(s//m, s//r) == s//d
                assert q//gcd(q, s//d) == d//gcd(k, d)
                pairs += 1
    for a in range(1, 32):
        g = gcd(a, s)
        for z in range(1, 32):
            h = gcd(z, s//g)
            assert g*h == gcd(a*z, s)
            for m in ds:
                if m % (g*h):
                    continue
                f = s//m
                assert gcd(a//g, f) == gcd(z//h, f) == 1
                assert gcd(a//g, m//g) == gcd(z//h, m//(g*h)) == 1
                splits += 1

for k in [Q(1, 3) + Q(1, 10**i) for i in range(2, 23)] + [
        Q(2, 5) - Q(1, 10**i) for i in range(2, 23)]:
    e = min(Q(1, 10**7), (2-5*k)/1000)
    sig = b = e/10
    rho = Q(1, 10**5)
    assert 5*k-2+2*sig < 0 and 3*k-Q(5, 4)+sig < 0
    assert b+max(-e, b-Q(1, 10), 2*b-Q(1, 5)) < 0
    assert rho > e and 2*rho < Q(1, 2000)
    assert Q(1, 3)-Q(1, 5)-sig > Q(1, 10)
    assert (Q(3, 16)-Q(1, 500))/2-(k+Q(11, 1000))/6 > Q(3, 1000)
    margins += 1
print("PASS: source hash;", spacing, "spacings;", pairs, "conductor pairs;",
      splits, "nonunit splits;", margins, "rational parameter tests.")
