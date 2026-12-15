from fractions import Fraction
from math import comb

def product(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            C[i+j]+=a*b
    return C
def reflect(A):return [(-1)**i*a for i,a in enumerate(A)]
def put(C,i,a):C[i]+=a
for k in range(1,31):
    n=2*k+1;m=n-3;u=2*m+3;v=(u*u-3)//2
    A=[comb(n,j) for j in range(n+1)]
    B=product(reflect([comb(m,j) for j in range(m+1)]),[1,u,v,-1])
    a=4*(2*k-1)**3*(2*k+1)
    rhs=product(A,reflect(A))
    for j in range(m+1): put(rhs,4+2*j,a*(-1)**j*comb(m,j))
    assert product(B,reflect(B))==rhs
    assert A[:3]==B[:3] and all(x>0 for x in B[::2])
    assert A[3]-B[3]==2*(m+1)*(m+3)*(2*m+1)//3
    if m>=2: assert -B[3]-k*n>0
    if m==2: assert [(-1)**i*(B[i]-A[i]) for i in range(3,6)]==[50,20,2]
    Q=sum(b*(-2)**i for i,b in enumerate(B[::2]))
    D=sum(b*(-2)**i for i,b in enumerate(B[1::2]))
    assert (Q*Q==D*D)==(k in (1,2))
    assert Q*Q+2*D*D==3**m*(2*m+5)**2*((2*m+1)**2+2)
    if k>=3: assert ((2*m+1)**2+2) % (3**(m-1)) != 0
    if k<=2: assert Fraction(1,4*a)==Fraction(1,(48,2160)[k-1])
print('PASS 30 exact spectral identities, parity and center norms; all displayed low-order values')


# Verifying a polynomial identity of bidegree <=5 on a 6x6 rational
# grid proves it identically by successive univariate interpolation.
for i in range(6):
    for j in range(6):
        x,y=Fraction(i,7),Fraction(j,7)
        z=1-x-y
        cyc=[(x,y,z),(y,z,x),(z,x,y)]
        assert 1+48*x*y*z == sum(a*(3-4*a)**2 for a,b,c in cyc)
        assert 1+2160*x*y*z == sum(a*(5-20*a+16*a*a+80*b*c)**2 for a,b,c in cyc)
print("PASS both explicit polynomial witnesses on the rational interpolation grid")
