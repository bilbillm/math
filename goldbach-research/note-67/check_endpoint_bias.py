"""Finite exact checks for EndpointBias-67. No analytic estimates are proved."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path


EXPECTED = "ed26af65f9dfc36a3ab3e6c05bb86464e0620c6dadd7d3cced4107121ac42370"
assert sha256(Path(__file__).with_name("EndpointBias-67.md").read_bytes()).hexdigest() == EXPECTED


def subsets(items):
    return [[x for k,x in enumerate(items) if mask & (1<<k)]
            for mask in range(1<<len(items))]


def cutoff_and_sign():
    # Intervals encode limiting exponents of the prime factors from (2).
    x = (Fraction(1,16),)*2
    p = Fraction(23,100), Fraction(24,100)
    v = Fraction(19,100), Fraction(195,1000)
    s = Fraction(255,1000), Fraction(26,100)
    hsigns = {1:1, 2:1, 3:-1, 6:-1}
    assert sum(hsigns.values()) == 0
    radial = -sum(h*eps for h,eps in hsigns.items())
    assert radial == 6
    for z, right, prod_sign, want in [(0,[s],-1,36),(2,[x,v],1,-66)]:
        counts = []
        for left_div in subsets([x,p]):
            good = 0
            for right_div in subsets(right):
                lo = sum(t[0] for t in left_div+right_div)
                hi = sum(t[1] for t in left_div+right_div)
                if hi < Fraction(13,40):
                    good += 1
                else:
                    assert lo > Fraction(1,3)
            counts.append(good)
        assert -prod_sign * radial * sum(counts) == want
        print("Residue, table row (14), signed coefficient numerator:",z,counts,want)


def local_factor(primes, a, b, n):
    out = Fraction(1)
    for p in primes:
        # Ramanujan sum at a prime and two pole factors.
        out *= (p-1 if n%p == 0 else -1)
        for k in (a,b):
            out *= 1 if k%p == 0 else Fraction(-1,p-1)
    return out


def check_local():
    from itertools import permutations
    total = 0
    for t,p,v,u in permutations([5,7,11,13,17,19],4):
        for z in [0,2]:
            a = 3*t*p
            b = v if z == 0 else 3*v*u
            n = t*p*u*v
            n *= (z*pow(n,-1,6))%6 or 6
            assert n%6 == z
            for h in subsets([2,3]):
                for d in subsets([t,p,v]+([u] if z == 2 else [])):
                    got = local_factor(h+d,a,b,n)
                    assert got == (-1)**(len(d)+(3 in h))
                    total += 1
    print("Ramanujan and model products for (13):",total)


def check_budget():
    a = Fraction(31,100)
    b = Fraction(27,100)
    goal = Fraction(5,3)-Fraction(1,200)
    assert Fraction(4,3)+(a+b)/2 < goal
    assert 1+(1+a)/2 < goal
    assert Fraction(1,3)-Fraction(13,40) == Fraction(1,120)
    assert Fraction(5,3)-Fraction(1,120) < goal
    assert 2*Fraction(5,3)-1 == Fraction(7,3)
    print("Power margins and squared exponent: OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assert.")
    cutoff_and_sign()
    check_local()
    check_budget()
