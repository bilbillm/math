"""Exact finite combinatorial examples; not a proof of the kernel limits."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

def capped_compositions(n, caps):
    d = len(caps)
    return sum((-1)**j * comb(m+d-1, d-1)
               for j in range(d+1)
               for J in combinations(caps, j)
               if (m := n-sum(x+1 for x in J)) >= 0)

def continuum_volume(caps):
    d = len(caps)
    return sum((-1)**j * max(1-sum(J), F(0))**(d-1)
               for j in range(d+1) for J in combinations(caps,j))

for d in (2,3,4):
    for n in (3,7,12):
        for caps in product(range(0,n+1,(n+1)//3),repeat=d):
            direct=sum(sum(v)==n for v in product(*(range(x+1) for x in caps)))
            assert direct == capped_compositions(n,caps)
assert continuum_volume([F(3,5),F(3,5)]) == F(1,5)
assert continuum_volume([F(3,5),F(1)]) == F(3,5)
assert continuum_volume([F(1,2)]*3) == F(1,4)
assert continuum_volume([F(1,3)]*3) == F(0)
print('PASS finite inclusion-exclusion counts and four exact simplex volumes')
