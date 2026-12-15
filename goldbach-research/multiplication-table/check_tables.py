#!/usr/bin/env python3
"""Small exact checks, not a proof of any analytic or limiting assertion."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod, factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError('Use Python without -O.')
base = Path(__file__).resolve().parent
hashes = {
    'Multiplicity-54.md': 'd2e9810dcdb0b95eed8288b398e29880cb876c8a60034bdee4a4eaaf21e3380e',
}
for name, h in hashes.items():
    assert sha256((base / name).read_bytes()).hexdigest() == h
print('PASS: frozen proof source(s)')


def rank(vertices, edges):
    labels = list(range(vertices))
    for i, j in edges:
        a, b = labels[i], labels[j]
        if a != b:
            labels = [b if x == a else x for x in labels]
    return vertices - len(set(labels))


def covered(n, edges):
    return len({i for e in edges for i in e}) == n


count = 0
for r, s in product(range(1, 5), repeat=2):
    possible = list(product(range(r), range(r, r+s)))
    for mask in range(1, 1 << (r*s)):
        E = [e for j, e in enumerate(possible) if (mask >> j) & 1]
        if not covered(r+s, E):
            continue
        gap = s*rank(r+s, E) - len(E) - s*(s-1)
        assert gap >= 0
        if r == s:
            assert (gap == 0) == (len(E) in {r, r*r})
        count += 1
print('PASS: rank inequality and equality cases', count)

count = 0
possible = list(product(range(3), range(3, 6)))
for code in product(range(3), repeat=9):
    levels = dict(zip(possible, code))
    edges = [e for e in possible if levels[e]]
    if rank(6, edges) != 5:
        continue
    forest = []
    for e in sorted(edges, key=levels.get, reverse=True):
        if rank(6, forest+[e]) > len(forest):
            forest.append(e)
    switch = 0
    for j in (2,1):
        F = [e for e in edges if levels[e] >= j]
        assert rank(6, F) == sum(levels[e] >= j for e in forest)
        if len(F) > rank(6, F) and not switch:
            switch = j
    for j in (1,2):
        F = [e for e in edges if levels[e] >= j]
        assert (len(F) > rank(6, F)) == (j <= switch)
    count += 1
print('PASS: maximum spanning tree and largest cycle scale', count)


def compositions(n, b):
    for cuts in combinations(range(1, n), b-1):
        x = (0,) + cuts + (n,)
        yield tuple(x[i+1]-x[i] for i in range(b))


count = 0
for k in range(3, 11):
    for b in range(2, k):
        d = k-b+1
        for r, s in product(compositions(k,b), repeat=2):
            assert prod(y**x for x,y in zip(r,s)) <= d**d
            count += 1
print('PASS: component inequality, integer form', count)

for caps in [(6,6), (3,7), (4,6,9), (4,5,6,7)]:
    tuples = list(product(*(range(1,n+1) for n in caps)))
    M = Counter(map(prod, tuples))
    assert sum(Fraction(1, M[prod(x)]) for x in tuples) == len(M)
    full = set(tuple(sorted(x)) for x in tuples)
    assert all(all(a <= b for a,b in zip(x,caps)) for x in full)
    for m in M:
        assert M[m] >= 1
    if caps == (6,6):
        assert M[12] == 4
print('PASS: product sampling and the small multiplication-table example')
