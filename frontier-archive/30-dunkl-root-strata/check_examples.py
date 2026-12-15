"""Exact d=2 coefficient-Lebesgue moment and finite-kernel examples."""
from fractions import Fraction as F
from math import comb

def S(j):
    return F(0) if j % 2 else F(2,j+1)

def uv_moment(i,j):
    return ((S(i+j+2)-(-1)**(j+1)*S(i+1))/(j+1)
            -(S(i+j+2)-(-1)**(j+2)*S(i))/(j+2))

# Integrating (u+v)^i(uv)^j(u-v) over -1<=v<=u<=1.
def from_roots(i,j):
    return sum(comb(i,k)*uv_moment(j+k,j+i-k) for k in range(i+1))

# In coefficient variables -2<=s<=2 and |s|-1<=p<=s*s/4.
def from_coefficients(i,j):
    top=F(2**(i+2*j+3), 4**(j+1)*(i+2*j+3))
    bot=sum(F(comb(j+1,k)*(-1)**(j+1-k)*2**(i+k+1), i+k+1)
            for k in range(j+2))
    return (1+(-1)**i)*(top-bot)/(j+1)

def solve(G,b):
    M=[list(row)+[F(v)] for row,v in zip(G,b)]
    for k in range(len(M)):
        assert M[k][k]>0
        d=M[k][k]
        M[k]=[x/d for x in M[k]]
        for j in range(len(M)):
            if j!=k:
                c=M[j][k]
                M[j]=[x-c*y for x,y in zip(M[j],M[k])]
    return [row[-1] for row in M]

for i in range(9):
    for j in range(9-i):
        assert from_roots(i,j)==from_coefficients(i,j),(i,j)
assert from_roots(0,0)==F(4,3)
pts=[(0,0),(2,1),(0,-1),(1,0)]
prev=[F(0)]*len(pts)
for n in range(5):
    bs=[(i,j) for i in range(n+1) for j in range(n+1-i)]
    G=[[from_coefficients(i+k,j+l) for k,l in bs] for i,j in bs]
    vs=[[F(s**i*p**j) for i,j in bs] for s,p in pts]
    vs1=[solve(G,v) for v in vs]
    K=[[sum(x*y for x,y in zip(v,w)) for w in vs1] for v in vs]
    assert K==list(map(list,zip(*K)))
    diag=[K[i][i] for i in range(len(pts))]
    assert all(d>=p for d,p in zip(diag,prev))
    if n==0: assert diag==[F(3,4)]*len(pts)
    if n==1: assert diag==[F(25,24),F(75,4),F(65,12),F(35,12)]
    prev=diag
    print(n, *(str(x) for x in diag))
print('PASS exact coefficient/root moments and finite Gram kernels; no asymptotic check')
