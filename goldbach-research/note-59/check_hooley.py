"""Finite checks for Four exponents. Python 3.9+, standard library only."""
from fractions import Fraction as F
from hashlib import sha256
from math import comb, gcd
from pathlib import Path

source = Path(__file__).with_name("FourExponents-59.md")
assert sha256(source.read_bytes()).hexdigest() == "79858251a20951e727826bcf56704939690430c004ab0e082132975e805e53a1"


def divisors(n):
    return [i for i in range(1, n + 1) if n % i == 0]


def mu(d):
    r, p = 1, 2
    while p * p <= d:
        if d % p == 0:
            d //= p
            r = -r
            if d % p == 0:
                return 0
        p += 1
    return -r if d > 1 else r


def chi(d):
    return (0, 1, -1)[d % 3]


def scan(ds, f, num, den):
    # Ratio bound on endpoints is num/den. A lower endpoint is OPEN,
    # so the extreme divisors in a block must have ratio strictly smaller.
    best = 0
    for i, a in enumerate(ds):
        score = 0
        for d in ds[i:]:
            if d * den >= num * a:
                break
            score += f(d)
            best = max(best, abs(score))
    return best


def windows(ds, f, num, den):
    # Fix the included rightmost divisor; move the open endpoint as far
    # left as permitted or onto an earlier divisor. Work with integers.
    best = 0
    for b in ds:
        for a in (0, *ds):
            if a >= b:
                break
            best = max(best, abs(sum(f(d) for d in ds
                       if a < d <= b and d * num > b * den)))
    return best


ds = divisors(30)
assert sum(mu(d) for d in ds if 4 < d <= 10) == 1
assert sum(mu(d) for d in ds if 5 < d <= 10) == 2
assert scan([1, 2], lambda d: 1, 2, 1) == 1
count = separated = 0
for n in range(1, 101):
    ds = divisors(n)
    for num, den in ((5, 4), (3, 2), (2, 1), (3, 1), (7, 2), (100, 1)):
        for f in (mu, chi, lambda d: 1):
            h = scan(ds, f, num, den)
            assert h == windows(ds, f, num, den)
            for p in (2, 3, 7, 13, 101, 307):
                if gcd(p, n) > 1:
                    continue
                new = sorted(ds + [p * d for d in ds])
                value = scan(new, f, num, den)
                assert value <= (1 + abs(f(p))) * h
                count += 1
                if p * den >= n * num:
                    assert value == h
                    separated += 1

for t in range(1, 16):
    A, rho, C = 2**(2*t-1), 2**t, comb(2*t, t)
    assert C <= A
    if t == 1:
        continue
    y0 = F(t, A-1)
    y1 = max(2*y0, F(t, A-rho), F(1, A-C))
    if t == 2:
        assert y1 == F(4, 7)
    for y in (y1 / 2, y1, 2 * y1):
        M = max(y, rho*y-t, C*y-2*t+1, A*y-2*t)
        assert (M == A*y-2*t) == (y >= y1)
        old = max(y, A*y-t)
        worst = max(y, rho*y-t, C*y-2*t+1, A*y+1-2*t)
        assert (worst < old) == (y > y0)

for t, predicted, upper in ((1, F(9, 10), F(1, 2)), (2, F(14, 5), 2)):
    assert 2**t - t - 1 + F(9, 10)*t == predicted > upper
    assert max(0, 2**t - t - 1, comb(2*t, t) - 2*t) <= upper

print(f"PASS: frozen source, {count} prime extensions ({separated} separated),")
print("finite interval checks, real-character thresholds and interior examples.")
