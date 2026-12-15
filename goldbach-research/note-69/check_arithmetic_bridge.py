"""Finite exact checks for ArithmeticBridge-69. No analytic estimates are proved."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, lcm
from pathlib import Path


EXPECTED = "e2766872185b2ed8976bf4e1d6ea3a290f3972fb63bf792a9d33a29b0a934ad1"
assert sha256(Path(__file__).with_name("ArithmeticBridge-69.md").read_bytes()).hexdigest() == EXPECTED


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


def prime(p):
    return p > 1 and not any(p%d == 0 for d in range(2, isqrt(p)+1))


def conv(x, y, n):
    return sum(x[k]*y[n-k] for k in range(1, n))


def check_centering():
    count = 0
    # Small integer weights replace log p. The identities are bilinear.
    for n in range(5, 38):
        for Q in (1, 3, 6):
            for U in (1, 3):
                S, R, X, K = {}, {}, {}, {}
                for a in range(1, 6):
                    K[a] = [0]+[h(q, a)/a for q in range(1, Q+1)]
                    S[a] = [k//a if k%a == 0 and k//a > U and prime(k//a)
                            else 0 for k in range(n)]
                    R[a] = [sum(K[a][q]*c(q, m) for q in range(1, Q+1))
                            for m in range(n)]
                    X[a] = [u-v for u, v in zip(S[a], R[a])]
                for a in S:
                    for b in S:
                        J = sum(c(q, n)*K[a][q]*K[b][q] for q in range(1, Q+1))
                        Z = (n-1)*J
                        def linear(r, s):
                            return sum(K[s][q]*sum(k*c(q, n-r*k)
                                   for k in range(U+1, (n-1)//r+1) if prime(k))
                                   for q in range(1, Q+1)) - Z
                        I, Iop = linear(a, b), linear(b, a)
                        assert conv(S[a], R[b], n) == I+Z
                        assert conv(R[a], S[b], n) == Iop+Z
                        ER = conv(R[a], R[b], n)-Z
                        assert conv(X[a], X[b], n) == conv(S[a], S[b], n)-I-Iop-Z+ER
                        count += 1
    print("Positive-prefix convolution identities:", count)


def check_factors():
    count = 0
    for p in [2, 3, 5, 7]:
        for a in range(4):
            for b in range(4):
                for n in range(4):
                    exps = (a, b, n)
                    v = min(exps)
                    j = exps.count(v)
                    got = sum(c(p**k, p**n)*h(p**k, p**a)*h(p**k, p**b)
                              for k in range(v+3))
                    want = p**v*(1+(p-1)*Fraction(-1, p-1)**j)
                    assert got == want
                    count += 1
    print("Prime-power local factors, including parity:", count)


def check_grid():
    from collections import Counter
    count = 0
    for q in range(1, 36):
        for s in range(1, 36):
            d = lcm(q, s)
            obs = Counter((t*(d//q)-j*(d//s)) % d
                          for t in range(q) for j in range(s))
            assert len(obs) == d and set(obs.values()) == {gcd(q, s)}
            count += 1
    print("Pairs of complete rational grids:", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assert.")
    check_centering()
    check_factors()
    check_grid()
