"""Exact illustrative arithmetic; not a formal verifier of the theorem."""
from fractions import Fraction as Q
from itertools import product

# The elementary boundary-factor substitution preserves the quadratic module.
for p in range(21):
    x = Q(p,20)
    assert x*(1-x) == x*(1-x)**2 + (1-x)*x**2

# Verify the telescoping certificate blueprint on rational sample values.
for v in product(range(4), repeat=4):
    c = (Q(2), Q(3), Q(5), Q(7))
    f = tuple(Q(a,3)**2 for a in v)
    def mul(xs):
        r = Q(1)
        for x in xs:
            r *= x
        return r
    assert mul(c)-mul(f) == sum(
        (c[i]-f[i])*mul(f[:i])*mul(c[i+1:]) for i in range(4)
    )
    assert 2*sum((a+1)//2 for a in v)+1 <= sum(v)+len(v)+1

# Within Q(sqrt(2)) without floating point, compare calibration constants.
def mult(a,b):
    return a[0]*b[0]+2*a[1]*b[1], a[0]*b[1]+a[1]*b[0]
s = mult((-1,1),(-1,1))
s = tuple(4*a for a in mult(s,s))
assert s == (68,-48) # 4(sqrt(2)-1)^4
# (68-1/16) > 48 sqrt(2), both sides positive, by rational squaring.
assert Q(68)-Q(1,16) > 0
assert (Q(68)-Q(1,16))**2 > 2*48**2
print("PASS exact product identities, budget samples and two known calibrations")
