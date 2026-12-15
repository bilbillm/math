#!/usr/bin/env python3
"""Small exact checks, not a proof of any analytic or limiting assertion."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError('Use Python without -O.')
base = Path(__file__).resolve().parent
hashes = {
    'RandomProducts-54a.md': '7e4c4cf3866504dc7e850dce42f5d080fdb69584e5cf6bc60d761537f5c5db42',
}
for name, h in hashes.items():
    assert sha256((base / name).read_bytes()).hexdigest() == h
print('PASS: frozen proof source(s)')



# Exact enumeration of the two-color experiment with 2+1 slots.
# All coin outcomes are equally likely here. Condition on planting
# distinct entries in their assigned colors.
N = 6
pop = range(1,N+1)
inputs = list(permutations(pop, 3))
total = anchored = pcount = 0
for mask in range(1 << (2*N)):
    A = [x for x in pop if mask >> (x-1) & 1]
    B = [x for x in pop if mask >> (N+x-1) & 1]
    all_entries = list(product(A, A, B))
    rows = [x for x in all_entries if len(set(x)) == 3]
    full = Counter(map(prod, all_entries))
    unique = Counter(map(prod, rows))
    groups = Counter(tuple(sorted(x)) for x in rows)
    total += len(rows)
    pcount += len(all_entries)
    assert sum(Fraction(1,unique[prod(x)]) for x in rows) == len(unique)
    assert sum(Fraction(1,groups[tuple(sorted(x))]) for x in rows) == len(groups)
    ratio = sum(Fraction(full[prod(x)],unique[prod(x)]) for x in rows)
    assert ratio <= len(all_entries)
    anchored += ratio
assert total == len(inputs) * (1 << (2*N-3)) and anchored <= pcount
print('PASS: planted weighting, permutations and repeated-coordinate comparison, 4096 tables')

# For a fixed distinct input, summing over all distinct output tuples
# has probability cost one half for each unmatched color-value pair.
for x in inputs:
    forced = {(0,x[0]),(0,x[1]),(1,x[2])}
    for y in inputs:
        if prod(x) != prod(y):
            continue
        needed = {(0,y[0]),(0,y[1]),(1,y[2])}
        J = forced - needed
        assert len(J) == len(needed - forced)
        assert prod(v for c,v in J) == prod(v for c,v in needed - forced)
        assert (1 << (2*N-len(forced | needed))) == Fraction(1, 2**len(J))*(1 << (2*N-3))
print('PASS: shared-color cancellation and residual exposure')
