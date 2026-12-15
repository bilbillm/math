"""Selected rational margins; no third-party dependencies."""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Enable Python assertions.")


def small(n):
    return F(1, 10**n)


assert F(3, 8)/(1+small(6)) > F(78,100)**4
assert (F(56,100)**2-F(1,4))*F(4,3) > F(8,100)
assert 12*((1+small(105))/(1-small(105))-1) < small(100)
N = 10**16
assert 6*N*N*small(50) < F(1,100)
t, eta = F(1,10), small(10)
assert N*eta == 10**6
assert small(100)/eta == small(45)**2
assert 4*small(45)+2*t/(N*eta)+t*t/N+19*eta*t*t+t*t/(2*N**2) < small(4)
assert (small(4)/t**2+t**2/12)*F(2*N**2,N**2-1) < F(8,100)
print("3:1 direction lower and both transverse upper bounds: PASS")
assert (1+small(105))/(1-5*small(102))-1 < 6*small(102)
assert 12*6*small(102)/small(51) < small(48)
assert 10**160*small(51) == 10**109
assert small(109) < small(105)
print("uniform clique mixture and second-slack threshold: PASS")

