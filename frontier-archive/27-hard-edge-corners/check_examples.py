"""Optional exact checks of normalizations; this is not a proof checker."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product

# Tensor Legendre at the cube vertex, with one total-degree budget.
for d in range(1,5):
    for n in range(10):
        grid = 0
        for ks in product(range(n+1), repeat=d):
            if sum(ks)>n: continue
            term = 1
            for k in ks: term *= 2*k+1
            grid += term
        series = sum(comb(d,j)*comb(n-j+2*d,2*d)
                     for j in range(min(d,n)+1))
        assert grid == series
    assert sum(Q(comb(d,j),factorial(2*d)) for j in range(d+1)) == Q(2**d,factorial(2*d))

# Exact power-series normalization across the negative exponent range.
def rising(a,k):
    v = Q(1)
    for j in range(k): v *= a+j
    return v
def coeff(a,k):
    return Q((-1)**k,4**k*factorial(k))/rising(a+1,k)
for a in (Q(-3,4), Q(-1,2), Q(0), Q(1,3), Q(2)):
    for k in range(18):
        assert coeff(a,k) == (1+Q(k)/(a+1))*coeff(a+1,k)
assert [coeff(Q(-1,2),k) for k in range(15)] == [Q((-1)**k,factorial(2*k)) for k in range(15)]
print("PASS exact Legendre cube calibration and normalized Bessel recurrence")
