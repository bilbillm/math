"""Exact finite checks for Note 84. They do not prove the analytic bounds."""
from fractions import Fraction as F
from itertools import product

# Exponents scaled by 1680; the t grid has step 1/105.
b = 1680
grid = negative_w = positive_d = equality = 0
for t in range(0, 193, 16):
    Delta = 84 + t//16
    for wp in range(0, Delta+1, 4):
        for u in range(0, Delta-wp+1, 4):
            for sig in range(0, u+1, 4):
                for delta in sorted({0, t//3, 2*t//3, t}):
                    e = t-delta
                    w = wp-e
                    # The closed boundary is included. c=0 permits the full d0 range.
                    # Triple the scale to handle (10) without floating-point numbers.
                    for jump in sorted({-4*wp, -wp, 0, wp}):
                        m3 = 2016+jump
                        g3 = 4032-3*wp
                        lam = max(0, 3*wp + 2*jump - 6*sig)
                        H3 = 6*u+6*sig+lam
                        z3 = 6048 + 3*wp - 3*t + 6*u + 12*sig + 2*lam
                        A3 = 6*b + m3-3*t
                        assert 2*m3 < 3*b-3*u
                        assert 2*(3*b-m3) < 6*b-m3 < 6*b-6*u
                        assert m3 - (1008+3*w) - 6*u > 0
                        assert m3-6*u-lam > 3*sig
                        assert H3 <= 1008+3*t//4-7*wp
                        assert 8*z3 <= 60480-15*t-40*wp
                        assert H3+3*sig < m3 and z3 < min(4*m3, 6*b-3*t-m3)
                        assert max(2*z3-A3, z3+3*t-3*b+3*u) <= 3024
                        assert 2*H3+3024-g3-m3 < 0 and 2*H3-g3 < 0
                        assert 2*z3-A3-2*m3 < 0
                        assert 4*H3-2*g3+2*z3-A3 < 0
                        second = 2*H3-g3+4*z3-12*b-4*m3+6*t
                        assert second <= -15*wp
                        if u+wp < Delta:
                            assert second < -15*wp
                        if second == 0:
                            assert u == sig == Delta and wp == jump == 0
                            equality += 1
                        grid += 1
                        negative_w += (w < 0)
                        positive_d += (jump > 0)
assert negative_w and positive_d and equality

# Incomplete occupancy terms in (14), (18)-(20), in arbitrary integer units.
folded = 0
for t in range(20):
    for delta in range(t+1):
        for h in range(t+1):
            for k in range(min(delta, h)+1):
                for lam_raw in (-8, -2, 0, 1, 5):
                    drift = max(0, lam_raw+delta-h) - max(0, lam_raw)
                    assert drift <= delta-k
                    assert 6*k-4*delta-2*h+drift <= 0
                    assert 10*k-8*delta-3*h+2*drift <= -delta
                    folded += 1

# Direct CRT lift at rational cell centers for pairs of distinct small primes.
crt = 0
for p, q in product((2, 3, 5, 7, 11, 13), repeat=2):
    if p == q:
        continue
    lookup = {(k % p, k % q): k for k in range(p*q)}
    for h, a, b0 in product(range(7), range(p), range(q)):
        y = F(h, 7)
        alpha = (y + lookup[a, b0])/(p*q)
        assert ((y+a)/p - q*alpha).denominator == 1
        assert ((y+b0)/q - p*alpha).denominator == 1
        crt += 1

assert F(19, 10)+F(33, 70) == F(37, 16)+F(33, 560)
assert F(19, 8)-F(1, 800) == F(237375, 100000)
print("graph:", grid, "negative w:", negative_w, "positive d0:", positive_d)
print("closed equalities:", equality, "folded drift:", folded, "CRT lifts:", crt)
