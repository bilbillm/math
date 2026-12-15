"""Optional checks for the rational margins in UniformGraphGap.
These arithmetic checks do not replace the proof. No third-party modules.
"""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Please use standard Python without -O or PYTHONOPTIMIZE.")


def ten(b):
    return F(1, 10**b)


N = 10**16
eps = ten(6)
T = 1+eps
d = ten(48)
delta = 4*N*d
root_delta = 2*ten(16)
assert root_delta**2 == delta
assert N*delta == 4*ten(16)
assert 12*ten(50) < d
assert 2*(1+(F(22, 7)**2)/2) < 12
assert (F(265, 100)-2*root_delta)**2 > 7+delta
assert 24/T-F(19, 2) > (F(38, 10)+3*root_delta)**2
assert F(3, 2)*F(265, 100)**2 < F(38, 10)**2
print("n = 3: axis < 2.65; negative test > 3.8")

assert 2*2*ten(8) < eps
assert (1+eps)**3 <= (1+2*eps)**2
assert 1-T*F(125, 384) > (F(82, 100)+4*root_delta)**2
assert 1+T*F(3, 128) < (F(41, 40)-root_delta)**2
assert (1+2*eps)**2/6 < F(41, 100)**2
assert (1+2*eps)**2/18 < F(236, 1000)**2
assert F(7, 9)**2/2/(1-F(7, 9)**2/12) < F(1, 3)
assert F(41, 100)+F(41, 40)*F(1, 3) < F(80, 100)
assert F(236, 1000)+F(41, 40)*F(6, 11) < F(80, 100)
for n in range(5, 10000, 2):
    assert F(n**3, 2*(n-1)**3*(n-2)) <= F(125, 384)
    assert F(n-2, 8*(n-1)**2) <= F(3, 128)
    assert 2*n*(n-1)**2*(n-2)/T >= F(n**4, 4)
print("n >= 5 comparison margins: > 0.82 and < 0.80")
print("additional sample: 4998 odd n from 5 to 9999")

eta = ten(16)
t = ten(4)
assert 2*d/eta == 2*ten(32)
assert 4*2*(N-1)**2*(N-2)/(T*N**3) > 4
cost = 9**2*2 + 9**4*2*16//24
assert cost == 8910 and cost < 9000
assert (9000+37)/(1-37*eta) < 10000
assert 144+12+F(54, N**2) < 200
assert F(3, 2)**2 > 2
assert 1000*t**3 == ten(9)
assert 4*ten(32)+2*10000*eta*t*t < (15*ten(11))**2
assert 4*t**4-4*10000*eta*t*t > (2*9*ten(9))**2
assert ten(9)+3*15*ten(11) < 9*ten(9)
print("large degrees: diagonal > 9e-9 vs remainder and three axes < 1.45e-9")

# Sample exact support of the Fejer frequency mask (no trigonometric floats).
for n in range(3, 156, 2):
    for h in {0, 1, n//3, n//2, n-1}:
        for freq in range(-n, n+1, 2):
            nearest = abs((freq+2*n) % (2*n)-n)
            if nearest <= h:
                assert abs(freq) >= n-(h-h%2)
print("sampled discrete Fourier aliases for odd degrees through 155")
print("PASS optional rational arithmetic checks")

