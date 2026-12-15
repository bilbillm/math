"""Optional exact examples, not a checker for the all-degree proof."""
from fractions import Fraction as Q
from math import comb

# Barycentric triangle identity and the coordinate split used for localization.
for i in range(9):
    for j in range(9-i):
        x,y=Q(i,8),Q(j,8)
        z=1-x-y
        S=x*x+y*y+z*z
        assert x*y*z == 2*(x*(y*z)**2+y*(z*x)**2+z*(x*y)**2)+x*y*z*S
        for d in [1,3,10,25]:
            for t in [x,y,z]:
                h=t*(1-(1-t)**(2*d+1))
                a=(1-t)**(2*d+2)
                b=t*t*(1-t)**(2*d)
                assert t==h+t*a+(1-t)*b
                assert 0<=h<=t and 0<=a<=1 and b<=(1+Q(d))**(-2)
                assert t*a<=Q(1,2*d+3)
print("PASS rational barycentric identity and localization split examples")

# For the unweighted product of four parts the remaining two have x+y=1.
for i in range(31):
    a=Q(i,30)
    assert a*(1-a)<=Q(1,4)
assert Q(1,2)**2/16==Q(1,64)
assert max(Q(3),Q(1),Q(1))/16==Q(3,16)
print("PASS explicit simplex face-maximum calibrations")
