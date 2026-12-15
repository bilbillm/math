"""Finite consistency checks only; not a proof of an asymptotic estimate."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O; assertions are the checks.")
folder = Path(__file__).resolve().parent.parent / "papers"
assert sha256((folder / "45-lattice-volume.pdf").read_bytes()).hexdigest() == "19dadfdbe43f97fb12263f0a1107a71b350899cd2071c21f5e29b10303230bb0"
assert sha256((folder / "45-lattice-volume.tex").read_bytes()).hexdigest() == "ce587fd0293674a1ecffb9000a4aa0bb824dde452952821b054424d2248bcfdb"
print("PASS: 45-lattice-volume PDF and TeX fingerprints")

@lru_cache(maxsize=None)
def mu(x):
    t=1
    for q in range(2,x+1):
        if x%q:continue
        x//=q
        if x%q==0:return 0
        t=-t
    return t
@lru_cache(maxsize=None)
def c(q,x):
    return sum(d*mu(q//d) for d in range(1,q+1) if not q%d and not x%d)
def phi(q):return sum(gcd(v,q)==1 for v in range(1,q+1))
assert [x for x in range(1,100) if x%6==0 and (100-x)%10==0]==[30,60,90]
assert not any(x%6==0 and (101-x)%10==0 for x in range(1,101))
assert F(98*gcd(6,10),6*10)==F(49,15)
tested=0
for h,k,n in product(range(1,23),range(1,21),range(1,38)):
    g=gcd(h,k)
    period=h*k//g
    exact=sum(x%h==0 and (n-x)%k==0 for x in range(period))
    assert exact==(n%g==0)
    ram=sum(c(q,n) for q in range(1,g+1) if g%q==0)
    assert F(exact,period)==F(ram,h*k)
    tested+=1
print('PASS: example and %d full lattice periods including insoluble pairs'%tested)

# Two signed arrays: direct count via free integers i,j versus a scan in x.
X=144
w={(1,4):1,(2,5):-1,(3,1):1,(1,6):1,(2,6):1,(3,4):-1}
v={(1,6):1,(2,2):-1,(3,3):-1,(1,7):-1,(2,4):1}
def gate(a,b,d,f,x,mode):
    if not (4<a<=19 and 4<b<=19):return False
    if mode==0:return True
    if mode==1:return d>=2 and f<=2 and 3*a<=2*b
    if mode==2:return 45<a*b<=185 and b<=a and 26<=x<=102
for sign,mode in product((1,-1),range(3)):
    s=[0]*(X+1)
    for (d,p),(f,l) in product(w,v):
        h,k=d*p,f*l
        for i,j in product(range(1,1+X//h),range(1,1+X//k)):
            n=h*i+sign*k*j
            if 1<=n<=X and gate(d*i,f*j,d,f,h*i,mode):
                s[n]+=w[d,p]*v[f,l]
    t=[0]*(X+1)
    for x,y in product(range(1,X+1),repeat=2):
        n=x+sign*y
        if not 1<=n<=X:continue
        for (d,p),(f,l) in product(w,v):
            if x%(d*p)==0 and (n-x)%(f*l)==0 and gate(x//p,y//l,d,f,x,mode):
                t[n]+=w[d,p]*v[f,l]
    assert s==t and max(map(abs,t))>0
print('PASS: two signs and three exact box tests with nonseparable signed coefficient arrays')

def m(q,u):return sum(F(mu(d),d) for d in range(q,u+1,q))
def b(q,u):return m(q,u)**2+m(2*q,u)**2
for u in [2,3,5,6,7,8,9,10]:
    period=2*3*5*7
    R=[]
    for n in range(2,2*period+1,2):
        z=sum(b(q,u)*c(q,n) for q in range(1,u+1,2))
        assert z==sum(m(q,u)**2*c(q,n) for q in range(1,u+1))
        R.append(z)
    assert sum(R)==period*b(1,u)
    assert sum(z*z for z in R)==period*sum(phi(q)*b(q,u)**2 for q in range(1,u+1,2))
print('PASS: exact odd-modulus profile, means and second moments for eight fixed cutoffs')

for r in [F(2),F(5,2),F(3),F(4),F(10),F(1000)]:
    s=3*r/(8*(3*r-2))
    assert F(1,8)<=s<=F(3,16)
    assert F(21,8)+s==3-(2-2/r)*s==3-3*(r-1)/(4*(3*r-2))
    assert 3+2*s-2*F(3,8)<=F(21,8)+s
assert F(21,8)+F(1,8)==F(11,4)
assert F(21,8)+F(3,16)==F(45,16)
assert F(11,4)-F(15,8)==F(7,8)
assert F(11,4)-2+F(1,8)==F(7,8)
assert F(3,8)+F(1,3)==F(17,24)
print('PASS: variation exponent balance, rational tails, normalization and interval threshold')
