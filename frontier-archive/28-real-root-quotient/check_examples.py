"""Exact small quotient-kernel checks, optional; not a theorem checker."""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod

e = [
    {(1,0,0):1,(0,1,0):1,(0,0,1):1},
    {(1,1,0):1,(1,0,1):1,(0,1,1):1},
    {(1,1,1):1},
]
one = {(0,0,0):1}
def mul(a,b):
    o={}
    for u,c in a.items():
        for v,d in b.items():
            z=tuple(x+y for x,y in zip(u,v))
            o[z]=o.get(z,0)+c*d
    return o
def ev(a,x):
    return sum(c*prod(t**k for t,k in zip(x,u)) for u,c in a.items())
def integ(a):
    return sum(c*prod(F(2,k+1) if k%2==0 else 0 for k in u)
               for u,c in a.items())
def solve(M,b):
    A=[list(map(F,row))+[F(v)] for row,v in zip(M,b)]
    for k in range(len(A)):
        assert A[k][k]>0
        x=A[k][k]
        A[k]=[t/x for t in A[k]]
        for i in range(len(A)):
            if i!=k:
                x=A[i][k]
                A[i]=[a-x*b for a,b in zip(A[i],A[k])]
    return [row[-1] for row in A]
def leg(k,x):
    return [F(1),x,(3*x*x-1)/2][k]
def line(n,x,y):
    return sum(F(2*k+1,2)*leg(k,x)*leg(k,y) for k in range(n+1))
points=[(F(-1,2),F(0),F(1,3)),(F(1,4),)*3,(F(-1),F(1),F(1))]
for n in range(3):
    bs=[]
    for v in product(range(n+1),repeat=3):
        if sum(v)>n: continue
        p=one
        for j,m in enumerate(v):
            for _ in range(m):
                p=mul(p,e[j])
        bs.append(p)
    G=[[integ(mul(a,b)) for b in bs] for a in bs]
    for x in points:
        for y in points:
            vx=[ev(p,x) for p in bs]; vy=[ev(p,y) for p in bs]
            K=sum(a*b for a,b in zip(vx,solve(G,vy)))
            K0=sum(prod(line(n,s,t) for s,t in zip(x,yy))
                   for yy in permutations(y))/6
            assert K==K0,(n,x,y)
print("PASS 27 exact d=3 quotient kernel evaluations, also at coincident roots and endpoints")
