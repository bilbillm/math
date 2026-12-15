from fractions import Fraction as F

def mul(P,Q):
    R=[0]*(len(P)+len(Q)-1)
    for i,a in enumerate(P):
        for j,b in enumerate(Q):R[i+j]+=a*b
    return R
def reflect(P):return [(-1)**i*x for i,x in enumerate(P)]

for t in [F(1),F(3,2),F(2),F(3)]:
    alpha=t*t-1
    for n in range(3,32,2):
        u=2*n-4+t
        v=(u*u-3-alpha)/2
        d=t*((u+t)**2-2)/2
        y=v*v-3-2*alpha+2*u*d
        a=n-2+t
        assert d*d==t*t*(1+y)
        assert y==4*a*a*(a*a-1)
        B=[1,u,v,-d]
        assert mul(B,reflect(B))==[1,0,-3-alpha,0,3+2*alpha+y,0,-t*t*(1+y)]
        assert u-(n-3)==n-1+t
        if t==2: assert y==4*n*n*(n*n-1)
print("PASS 60 exact common-affine spectral identities and translated cutoffs")

from fractions import Fraction as F
from math import comb
# Integer complex pairs for J and its expansion at i; this checks the
# split scale in §6, not the analytic Puiseux or positivity proof.
I=(0,1)
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def power(a,n):
    b=(1,0)
    for _ in range(n):b=mul(a,b)
    return b
for m in range(1,31):
    # J(w²)=(1+w²)^(2m). Expand w=i+v using the binomial formula.
    def expand(k):
        z=[0,0]
        for j in range(2*m+1):
            if 2*j>=k:
                a=comb(2*m,j)*comb(2*j,k)
                p=power(I,2*j-k)
                z[0]+=a*p[0];z[1]+=a*p[1]
        return tuple(z)
    assert all(expand(j)==(0,0) for j in range(2*m))
    assert expand(2*m)==((-1)**m*2**(2*m),0)
    assert F(2**(2*m+2),abs(expand(2*m)[0]))==4
assert F(5)+F(2,3)==F(17,3)
print("PASS 30 exact interior multiplicities and split-scale ratios")
