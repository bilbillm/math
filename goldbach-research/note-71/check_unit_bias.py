"""Finite exact checks for UnitBias-71. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd, lcm, prod
from itertools import combinations
from pathlib import Path


EXPECTED = "006fb17dbfaf5077a5db417e268db1b89cb2e835be31343bd36b3564fe724b55"
assert sha256(Path(__file__).with_name("UnitBias-71.md").read_bytes()).hexdigest() == EXPECTED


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


def subsets(values):
    return [subset for k in range(len(values)+1)
            for subset in combinations(values, k)]


def check_means():
    # Average c_q on the full period restricted to even n, with and
    # without the coprimality test. Use exact integers throughout.
    count = 0
    for primes in [(3, 5, 7, 11), (3, 5, 7, 13)]:
        m = prod(primes)
        rho = Fraction(prod(p-1 for p in primes), m)
        for q in range(1, 39):
            period = lcm(2*m, q)
            s_all, s_unit = 0, 0
            for n in range(2, period+1, 2):
                value = c(q, n%q)
                s_all += value
                if gcd(n, m) == 1:
                    s_unit += value
            assert Fraction(2*s_all, period) == int(2%q == 0)
            expect = rho*c(q//gcd(2, q), 1) if (2*m)%q == 0 else 0
            assert Fraction(2*s_unit, period) == expect
            count += period//2
    print("even target and coprimality samples:", count)


def check_weights():
    count = 0
    for primes in combinations((3, 5, 7, 11, 13, 17), 4):
        m = prod(primes)
        rho = Fraction(prod(p-1 for p in primes), m)
        for left in combinations(primes, 2):
            a = prod(left)
            b = m//a
            completed = 0
            for subset in subsets(primes):
                u = prod(subset)
                phi = prod(p-1 for p in subset)
                for t in (1, 2):
                    q = t*u
                    weight = h(q, a)*h(q, b)
                    assert weight == Fraction((-1)**len(subset), phi)
                    completed += rho*(-1)**len(subset)*weight
                    count += 1
            assert completed == 2
    print("local factors in the completed area:", count)


def check_constants():
    # Verify the combinatorial leading coefficients, NOT the analytic
    # claim about which coefficients survive the limit.
    left = (3, 5)
    right = (7, 11)
    counts = {}
    for i in (0, 1):
        for j in (0, 1):
            unit, all_even = 0, 0
            for subset in subsets(left+right):
                if len(subset) > 2:
                    continue
                if i and not set(subset).intersection(right):
                    continue
                if j and not set(subset).intersection(left):
                    continue
                for t in (1, 2):
                    unit += t
                    if not subset:
                        all_even += t
            counts[i, j] = (unit, all_even-unit, all_even)
    assert counts == {(0, 0): (33, -30, 3), (0, 1): (21, -21, 0),
                      (1, 0): (21, -21, 0), (1, 1): (12, -12, 0)}
    print("unit, off, all:", counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assert.")
    check_means()
    check_weights()
    check_constants()
