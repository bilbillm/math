"""Finite exact checks for CorrectedArcs-68. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path


EXPECTED = "ef54fff240e9ab694e9b21099676a1449a92559211998d2a6e72647deba5e502"
assert sha256(Path(__file__).with_name("CorrectedArcs-68.md").read_bytes()).hexdigest() == EXPECTED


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


def translated(q, t, w):
    return [q*w//gcd(t*w+j*q, q*w) for j in range(w)]


def check_translations():
    count = 0
    for w in range(1, 17):
        for q in range(1, 39):
            for t in range(q):
                if gcd(q, t) != 1:
                    continue
                for s in translated(q, t, w):
                    assert lcm(w, q) == lcm(w, s)
                    for a in range(w, 8*w, w):
                        assert h(q, a) == h(s, a)
                    count += 1
    print("Reduced translations and invariant multipliers:", count, 7*count)


def check_vanishing():
    count = 0
    for p in (2, 3, 5, 7, 11):
        w = p
        while w <= 36:
            for q in range(1, 31):
                for t in range(q):
                    if gcd(q, t) != 1:
                        continue
                    denoms = translated(q, t, w)
                    for j in range(1, 10):
                        if j % p:
                            b = (w//p)*j
                            assert sum(h(s, b) for s in denoms) == 0
                            count += 1
            w *= p
    print("Exact zero multiplier averages:", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assert.")
    check_translations()
    check_vanishing()
