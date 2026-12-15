"""Certified threshold brackets and finite checks for Note 60; stdlib only."""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path

source = Path(__file__).with_name("PeakThreshold-60.md")
assert sha256(source.read_bytes()).hexdigest() == "9f13b0adaebf5efc0d9ca851818ca9b56d7013e6a68e6948481c592ecbab8286"
SCALE = 10**27


def floor(x):
    return x.numerator // x.denominator


class I:
    """Closed rational intervals. Round OUT after each operation."""
    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        assert lo <= hi
        self.l = Q(floor(SCALE * Q(lo)), SCALE)
        self.h = Q(-floor(-SCALE * Q(hi)), SCALE)

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, r):
        r = as_i(r)
        return I(self.l + r.l, self.h + r.h)

    __radd__ = __add__

    def __sub__(self, r):
        return self + (-as_i(r))

    def __rsub__(self, r):
        return -self + r

    def __mul__(self, r):
        r = as_i(r)
        a = (self.l * r.l, self.l * r.h, self.h * r.l, self.h * r.h)
        return I(min(a), max(a))

    __rmul__ = __mul__

    def __truediv__(self, r):
        r = as_i(r)
        assert r.l > 0
        return self * I(1 / r.h, 1 / r.l)

    def __pow__(self, k):
        assert k >= 0
        y = I(1)
        for _ in range(k):
            y *= self
        return y

    def inside(self, a, b):
        assert Q(a) < self.l <= self.h < Q(b)


def as_i(x):
    return x if isinstance(x, I) else I(x)


def error(b):
    return I(-b, b)


def arctan_inv(n):
    a = sum(Q((-1)**k, (2*k+1) * n**(2*k+1)) for k in range(21))
    return I(a) + error(Q(1, 43 * n**43))


def log_small(x):
    z = (x-1)/(x+1)
    assert -Q(1, 3) <= z.l <= z.h <= Q(1, 3) + Q(1, SCALE)
    a = sum(2 * z**k / k for k in range(1, 62, 2))
    return a + error(4 * Q(34, 100)**63)


def exp_small(x):
    assert -1 <= x.l <= x.h <= 1
    a = I(1)
    fac = 1
    for k in range(1, 25):
        fac *= k
        a += x**k / fac
    return a + error(Q(3, 25 * fac))


def euler_alt(r):
    # The integral kernel for the m-th finite difference is
    # (1-exp(-t))**m; thus each difference is between 0 and 4**(-r).
    y = sum(sum(Q((-1)**k * comb(m, k), (4 + k)**r)
                for k in range(m+1)) / 2**(m+1) for m in range(48))
    return I(y, y + Q(1, 2**48 * 4**r))


PI = 16 * arctan_inv(5) - 4 * arctan_inv(239)
LOG2 = log_small(I(2))
LAM = I(1) / LOG2
DELTA = 1 - LAM + LAM * log_small(LAM)
ALT = {r: euler_alt(r) for r in range(2, 15)}


def row(s):
    s = as_i(s)
    z = s - 3
    assert -Q(1, 4) <= z.l <= z.h <= Q(1, 4)
    a = 2 * LOG2 - Q(5, 6)
    value = a*z
    deriv = a
    for r, c in ALT.items():
        value += (-z)**r * c / r
        deriv -= (-z)**(r-1) * c
    value += error(Q(2, 16**15))
    deriv += error(Q(2, 4 * 16**14))
    C = I(32) / (3*PI) * exp_small(value)
    x = (C * deriv - 1) / 2
    return C, x, (C - s + 1)/2


def G(j, s):
    C, x, psi = row(s)
    return j*psi + (2-j)*(1-DELTA)/2 - j*(s-1)*x


s0 = Q(14, 5)
C, _, psi = row(s0)
C.inside('3.04226', '3.04228')
assert G(2, s0).l > Q('0.058')
assert (2*psi - (exp_small(LOG2 * s0 / 2) - s0 / 2)).l > 0
for j, l, r, gl, gr in (
    (1, "3.2105921774", "3.2105921775", ".5702350839", ".5702350842"),
    (2, "2.8310980575", "2.8310980576", ".6898679397", ".6898679400"),
):
    l, r = Q(l), Q(r)
    assert G(j, l).l > 0 > G(j, r).h
    gamma = j * row(I(l, r))[1]
    gamma.inside(gl, gr)
    print(f"gamma_{j} in ({gl}, {gr})")

# Finite membership cap and disjoint signed lifts, independent of the
# numerical intervals. Every jump of a Möbius prefix is checked.
def support(n):
    factors = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        factors.append(n)
    return factors


def knots(ps):
    a = {1: 1}
    for p in ps:
        a.update({d*p: -v for d, v in a.items()})
    prefix = [0]
    for d in sorted(a):
        prefix.append(prefix[-1] + a[d])
    return prefix


tests = 0
for m in range(2, 2001):
    ps = support(m)
    a = knots(ps)
    assert a[-1] == 0
    shifted = knots(ps + [2003])
    assert shifted == a + [-x for x in a[1:]]
    for y in (2, 3, 5, 7, 11, 31, 97):
        small = [p for p in ps if p <= y]
        assert max(map(abs, a)) <= (2**(len(ps) - len(small))
                                    * max(map(abs, knots(small))))
        tests += 1
print("PASS: source, thresholds, disjoint sign lifts,",
      tests, "finite prefix-envelope checks.")
