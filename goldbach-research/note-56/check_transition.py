"""Exact finite checks of selected identities in Note 56, not an analytic proof."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, accumulate, product
from math import prod
from pathlib import Path

draft = Path(__file__).with_name("CriticalFactor-56.md")
assert sha256(draft.read_bytes()).hexdigest() == (
    "540b1232bb864ee5b9c98c9fb1df6a4003d52a17439a57687c2c52ccb5410005"
)

def parts(x):
    return {prod(t): (-1)**j for j in range(len(x)+1) for t in combinations(x, j)}

def short(x, R, strict=False):
    return sum(a for d, a in parts(x).items() if d < R or (not strict and d == R))

def cyclic_check():
    # First occurrence of the final low level. Repeated cyclic starts
    # (if any) are counted with multiplicity as positions.
    tot = 0
    for j in range(1, 8):
        for word in product(range(-1, 4), repeat=j):
            h = -sum(word)
            if h <= 0:
                continue
            starts = [i for i in range(j) if
                      min([0]+list(accumulate((word[i:]+word[:i])[:-1]))) > -h]
            assert 1 <= len(starts) <= h
            if h == 1:
                walk = [0]+list(accumulate(word[:-1]))
                assert starts == [walk.index(min(walk))]
            tot += 1
    print("Cyclic low-level tests:", tot)

def trig_check():
    # As integer Laurent polynomials:
    # prod(1-x^(-t_j)) = 2 + sum pair cos*2 - sum single cos*2.
    from collections import Counter
    tot = 0
    for a,b,c in product(range(1,13),repeat=3):
        if a+b <= c:
            continue
        t = [a,b,-c,c-a-b]
        lhs, rhs = Counter(), Counter({0:2})
        for j in range(5):
            for term in combinations(t, j):
                lhs[-sum(term)] += (-1)**j
        for f in t[1:]:
            rhs[a+f] += 1
            rhs[-a-f] += 1
        for f in t:
            rhs[f] -= 1
            rhs[-f] -= 1
        assert all(lhs[i] == rhs[i] for i in set(lhs)|set(rhs))
        tot += 1
    print("Four-frequency Laurent identities:", tot)

def coefficients():
    # Exact coefficients in (14), use |sum a| as linear coefficient.
    tot = 0
    for row in product([-2, -1, 0, 1, 2], repeat=4):
        aa = [F(x,5) for x in row]
        actual = [F(1)]
        for x in aa:
            actual = [a+x*b for a,b in zip(actual+[0],[0]+actual)]
        deriv = [abs(sum(aa))] + [sum(abs(x)**j for x in aa) for j in range(2,5)]
        major = [F(1)]
        for j in range(1,5):
            major.append(sum(deriv[i]*major[j-1-i] for i in range(j))/j)
        assert all(abs(a)<=b for a,b in zip(actual,major))
        tot += 1
    print("Signed coefficient bounds:", tot)

def arithmetic():
    tot = 0
    for k in range(2,5):
        for g in combinations([2,3,5,7,11], k):
            # Zero signed area: sum mu(d) log d = log 1.
            assert prod(F(d)**m for d,m in parts(g).items()) == 1
            for q,r in [(137,139),(199,227)]:
                n = prod(g)*q*r
                for d in parts(g):
                    for R in [F(q*d), F(q*d*2+1,2), F(r*d)]:
                        if prod(g)<=R<q*r:
                            assert short(g+(q,r),R)==-short(g,R/q)-short(g,R/r)
                        assert short(g+(q,r),R)==-(-1)**k*short(g+(q,r),n/R,True)
                        tot += 1
            for d in parts(g):
                for w in [F(d), F(2*d+1,2)]:
                    # Reflection pairs closed with open at every endpoint.
                    assert short(g,prod(g)/w)==-(-1)**k*short(g,w,True)
    print("Complementary cutoff tests:", tot)

if __name__ == "__main__":
    cyclic_check()
    trig_check()
    coefficients()
    arithmetic()
    print("PASS")
