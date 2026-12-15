"""Finite consistency checks only; not a proof of an asymptotic estimate."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import product, permutations

if not __debug__:
    raise RuntimeError("Run without -O; assertions are the checks.")
folder = Path(__file__).resolve().parent.parent / "papers"
assert sha256((folder / "42-43-semiprimes.pdf").read_bytes()).hexdigest() == "b12ad89712057a337878b38a97435755e7e0424ccbdab421f97f81491aefa89b"
assert sha256((folder / "42-43-semiprimes.tex").read_bytes()).hexdigest() == "85ea4852e184ef44091d57746f37df01da3a669d7e2227f713aee823c43e6074"
print("PASS: 42-43-semiprimes PDF and TeX fingerprints")

from math import prod
from collections import Counter
from itertools import combinations
def mu(x):
    t=1
    for q in range(2,x+1):
        if x%q:continue
        x//=q
        if x%q==0:return 0
        t=-t
    return t
def c(q,x):
    return sum(d*mu(q//d) for d in range(1,q+1) if not q%d and not x%d)
def phi(q):return sum(gcd(v,q)==1 for v in range(1,q+1))
# Enumeration via the number (with multiplicity) of prime factors,
# compared with the exact one-per-pair representation by p*q, p<=q.
def factors(n):
    f=[]
    for a in range(2,n+1):
        while n%a==0:
            f.append(a); n//=a
    return f
X=256
ff={n:factors(n) for n in range(1,X+1)}
pr=[n for n,d in ff.items() if len(d)==1]
for P in [pr,[p for p in pr if 3<p<=13]]:
    pairs=[p*q for p,q in product(P,pr) if p<=q and p*q<=X]
    assert len(set(pairs))==len(pairs) and 25 in pairs
    assert sorted(pairs)==[n for n,d in ff.items() if len(d)==2 and d[0] in P]
    for s in (1,-1):
        for R,l in [(pr,1),(pairs,2)]:
            counts=Counter(x+s*y for x,y in product(pairs,R))
            for n in range(X//4,X//2+1,2):
                assert counts[n]==sum(len(ff[x])==2 and ff[x][0] in P and
                    len(ff[y])==l and (l==1 or ff[y][0] in P)
                    for x in range(1,X+1) for y in [s*(n-x)] if 1<=y<=X)
assert 15+31==21+25==46
print('PASS: ordinary ordered pairs, sums and differences, complete and restricted including squares')

checks=0
for t in [2,3,5,7,11,13]:
    m=t*t
    units=[v for v in range(m) if v%t]
    for a,b,sgn in product([1,t],[1,t],[1,-1]):
        actual=Counter((a*i+sgn*b*j)%m for i in units for j in units)
        for n in range(m):
            local=sum(F(c(q,a)*c(q,b)*c(q,n),phi(q)**2) for q in (1,t,m))
            assert local==F(actual[n]*m,len(units)**2)
            if t==2:
                if n%2==0:assert local==[2,0,4*(n%4==0)][(a==2)+(b==2)]
            else:
                ordinary=1+F(c(t,n),(t-1)**2)
                bval=F(1,t) if not n%m else F(t-2,t*(t-1)) if not n%t else 0
                mval=F(t-1,t*(t-2)) if n%t else 0
                assert local==ordinary*[1,t*mval,m*bval][(a==t)+(b==t)]
                f=mval-F(1,t)
                j=F(1,m) if not n%m else F(-1,m*(t-1)) if not n%t else 0
                assert f+f*f+bval-mval*mval==j
            checks+=1
print('PASS: %d local densities, including the even factor, and all three odd-prime cases of J'%checks)

# Test a nonempty finite CRT product. The off-diagonal sum is ORDERED.
pr=(3,5,7)
for t in pr:
    assert (1-F(1,(t-1)**2))*(1+F(1,t*(t-2)))==1
    assert (1-F(1,(t-1)**2))**2*(1+(F(t-1,t-2)**2-1)/t)==1+F(1,(t-1)**3)
h=sum(F(1,t) for t in pr)
for n in range(1,prod(pr)**2+1):
    H=K=B=J=0
    for t in pr:
        mval=F(t-1,t*(t-2)) if n%t else 0
        bval=F(1,t) if not n%(t*t) else F(t-2,t*(t-1)) if not n%t else 0
        f=mval-F(1,t)
        K+=2*H*f; H+=f
        B+=bval-mval**2
        J+=F(1,t*t) if not n%(t*t) else F(-1,t*t*(t-1)) if not n%t else 0
    assert 2*h*H+H**2+B==(2*h-1)*H+K+J
assert F(2,2)*F(3,2)==F(3,2) and 4-F(3,2)==F(5,2)
for a,b,e,d in product([F(2),F(3)], [F(5),F(7)], [F(-1),F(1)], [F(-1,3),F(0),F(2,3)]):
    assert a*(d*d*a+b+2*d*e)-(d*a+e)**2==a*b-e**2
print('PASS: CRT product, exact cancellation, ordered off-diagonal, Euler means and Gram determinant')

# Vaughan identity as a convolution identity, keeping one independent
# coordinate for each log prime, so equality is exact rather than rounded.
Y=90
def conv(a,b):
    r=[0]*(Y+1)
    for i in range(1,Y+1):
        for j in range(1,Y//i+1):r[i*j]+=a[i]*b[j]
    return r
def cap(a,w,small):
    return [v if (i<=w)==small else 0 for i,v in enumerate(a)]
mus=[0]+[mu(i) for i in range(1,Y+1)]
one=[0]+[1]*Y
for prime in (2,3,5,7,11):
    log=[0]+[ff[n].count(prime) for n in range(1,Y+1)]
    lm=conv(mus,log)
    for w in [1,2,4,8,15]:
        ms,mg=cap(mus,w,True),cap(mus,w,False)
        ls,lg=cap(lm,w,True),cap(lm,w,False)
        first=conv(ms,log)
        second=conv(conv(ms,ls),one)
        last=conv(mg,conv(lg,one))
        assert lm==[a-b+c+d for a,b,c,d in zip(first,second,ls,last)]
print('PASS: 25 exact Vaughan convolution tests, componentwise in log primes')
