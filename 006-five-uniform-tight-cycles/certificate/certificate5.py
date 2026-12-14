#!/usr/bin/env python3
"""Independent one-step marks on seven positions, r=5. Integer arithmetic only; no optimizer."""
from itertools import combinations, permutations
from fractions import Fraction

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

n = 7
V = tuple(range(n))
pairs = list(combinations(V, 2))
ix = {e:i for i,e in enumerate(pairs)}
D = 100_000
# Empty core: two scalar functions and a contrast on the five positions.
U = (-8203, 28981, 1281, -1926, -17590, 14532)
W = (-70114, -58143, -3326, 5002, 45730, 132679)
Z = (0, -35895, -842, -1267, -22954, 0)
# Occupied core: one scalar function per minority size. Index 0 means
# no neighbours; otherwise j for j minority, k+j for j majority.
R = {1:(18193,48717,0,0,2267,-27298), 2:(0,0,-35972,0,0,54128)}
# Additional contrast for three neighbours in the size-four class.
T = 49380
scale = 30*D*D

def representatives():
    """Strike out every distinct labelling as soon as a mask is used."""
    perms = [[1 << ix[tuple(sorted((pi[i],pi[j])))] for i,j in pairs]
             for pi in permutations(V)]
    seen = bytearray(1<<len(pairs))
    for mask in range(len(seen)):
        if seen[mask]: continue
        hit = [j for j in range(21) if mask>>j&1]
        for p in perms: seen[sum(p[j] for j in hit)] = 1
        yield mask
    assert all(seen)

def contrast(h,F,G):
    # 30 times average (1_F(i)-1_F(j))(1_G(i)-1_G(j)), i != j.
    num = 60*(h*len(F&G)-len(F)*len(G))
    assert num % (h*(h-1)) == 0
    return num//(h*(h-1))

def local_scores(N, u, v):
    """All scores at core [7] minus {u,v}; choose its mark independently."""
    F, G = N[u]-{v}, N[v]-{u}
    a, b = len(F), len(G)
    if v not in N[u]:
        yield 30*(U[a]*U[b]+W[a]*W[b]) + Z[a]*Z[b]*contrast(5,F,G)
        return
    def mono(S, A):
        return S <= A or S.isdisjoint(A)
    def valid(i, j, A):
        return mono(N[i]-{j}, A) and mono(N[j]-{i}, A)
    def neighbor_valid(i, j, w, A):
        # Slide the vacant pair {i,j} to {i,w}: w leaves the core, j enters.
        B = (A-{w})|{j} if w in A else A
        return valid(i, w, B)
    for k in (1, 2):
        for choice in combinations([i for i in V if i not in (u,v)], k):
            A = frozenset(choice)
            if not valid(u,v,A): continue
            if not all(neighbor_valid(u,v,w,A) for w in F): continue
            if not all(neighbor_valid(v,u,w,A) for w in G): continue
            i = a if F <= A else k+a
            j = b if G <= A else k+b
            yield scale + 30*R[k][i]*R[k][j] + (
                T*T*contrast(4,F,G) if k==1 and i==j==4 else 0)

def check():
    total = accepted = choices = 0
    best = None
    for mask in representatives():
        total += 1
        N = [set() for _ in V]
        for t,(u,v) in enumerate(pairs):
            if mask >> t & 1:
                N[u].add(v); N[v].add(u)
        possible = [list(local_scores(N,u,v)) for u,v in pairs]
        if not all(possible): continue
        accepted += 1
        choices += sum(map(len,possible))
        value = sum(max(options) for options in possible)
        if best is None or best[0] < value: best = (value,mask)
    print('representatives; admissible; local choices (including empty cores):',
          total, accepted, choices)
    print('maximum integer and a maximizing graph mask:', best)
    q = Fraction(best[0],len(pairs)*scale)
    print('maximum rational:', q)
    assert total == 1044
    assert q == Fraction(996652441,2000000000)
    print('PASS: independent one-step marks suffice.')

if __name__=='__main__': check()

