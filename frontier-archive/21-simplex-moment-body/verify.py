#!/usr/bin/env python3
"""Exact small witness on p. 2. No external libraries or solver.
Run with python3 verify.py. Assertions must remain enabled.
"""
from fractions import Fraction as Q
from decimal import Decimal, localcontext
from itertools import permutations
from math import prod

if not __debug__:
    raise RuntimeError("run without -O")

def leading(M):
    def det(A):
        k=len(A)
        return sum((-1)**sum(i>j for a,i in enumerate(p) for j in p[a+1:])
                   *prod(A[r][p[r]] for r in range(k))
                   for p in permutations(range(k)))
    return [det([row[:i] for row in M[:i]]) for i in range(1,len(M)+1)]

# Ordinary monomial moments through total degree four. For the
# fourth homogeneous layer use the explicit independent-review extension.
values = [
    [1],
    [Q(1,4), Q(1,4)],
    [Q(49,256), Q(-1,256), Q(49,256)],
    [Q(84,512), Q(1,512), Q(1,512), Q(84,512)],
    [Q(2,5), 0, Q(2,9), 0, Q(2,5)],
]
def L(i,j):
    return Q(values[i+j][j])

b=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
M=[[L(i+a,j+c) for a,c in b] for i,j in b]
mm=leading(M)
assert all(x>0 for x in mm)
assert mm[-1]==Q(903121532842603,16415620641765457920)
print("Order 2, free 6x6 leading minors:", *mm)

# Construct each 3x3 barycentric localizer directly from those moments.
coords=[[(1,0,1)],[(0,1,1)],[(0,0,1),(1,0,-1),(0,1,-1)]]
def triple(i,j,k):
    return sum(a*c*f*L(u+x+r,v+y+s) for u,v,a in coords[i]
               for x,y,c in coords[j] for r,s,f in coords[k])

for i,name in enumerate(("x","y","slack")):
    T=[[512*triple(i,j,k) for j in range(3)] for k in range(3)]
    t=leading(T)
    assert t==([84,83,292],[1,83,292],[13,153,4352])[i]
    assert all(x>0 for x in t)
    print("Order 2, 512 times",name,"localizer leading minors:",*t)

m=L(1,0)+L(0,1)
e=L(2,0)+2*L(1,1)+L(0,2)
D=-4*L(1,1)
r=1-2*m+e
ell=m-e
assert (m,e,D)==(Q(1,2),Q(3,8),Q(1,64))
for d in (1,3):
    T=[[r+d*d*ell,ell,0],[ell,e,d*(e+2*D)],[0,d*(e+2*D),ell+d*d*e]]
    lhs=4*d*d*(r+d*d*ell)*D*(e+D)
    rhs=ell*(e-m*m)
    assert leading(T)[2]==rhs-lhs
    assert lhs*4096=={1:50,3:1350}[d] and rhs*4096==64
    print("Order",(d+3)//2,"boundary test:",int(lhs*4096),"vs",int(rhs*4096))
    # Guide labels are rounded, not used in a proof.
    q=e*e+rhs/(d*d*(r+d*d*ell))
    with localcontext() as ctx:
        ctx.prec=40
        gap=((Decimal(q.numerator)/Decimal(q.denominator)).sqrt()-Decimal("0.375"))/8
        assert str(gap.quantize(Decimal("0.000001")))=={1:"0.004947",3:"0.000193"}[d]
        print("Guide: largest permitted magnitude of negative L(xy):",gap)

# Order-three impossibility via an independent direct polynomial
# verification of h+192xy in Q5. Use degree <=5 and the 6x6 unisolvent
# rational grid: equality at all nodes implies polynomial identity.
def certificate(x,y):
    h,z=x+y,x-y
    F=-4*h+24*h*h-16*z*z
    G=1+16*h-24*h*h
    C=-24+Q(80,3)*h
    def block(s):
        a=G+s*z*C+Q(16,3)*z*z
        b=Q(16,3)*(s*z*h-z*z)
        return a*a+2*b*b
    return (1-h)*F*F+x*block(1)+y*block(-1)

for x in range(6):
    for y in range(6):
        assert certificate(x,y)==x+y+192*x*y
assert m+192*L(1,1)==-Q(1,4)
print("Order 3: whole-degree-5 identity for x+y+192xy; table value -1/4.")
print("PASS exact example. General theorems are proved in the manuscript.")
