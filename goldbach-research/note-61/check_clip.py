"""Note 61: finite rational checks of the sieve and conductor calculations."""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import gcd, lcm, isqrt
from pathlib import Path

source = Path(__file__).with_name("ActualClip-61.md")
# The released copy corrects the dependency description. Undo just
# these two editorial changes in memory to compare with the reviewed draft.
text = source.read_bytes().decode()
edits = [
    ("No zero-free hypothesis is needed. At a low reduced",
     "The new post-marking tail bound does not need a\nDirichlet critical-line theorem. Preliminary marked deletion uses the upstream\nChowla estimates, which do use the primitive Dirichlet\ncritical-line theorem of Alpöge with Claude. No further\nzero hypothesis is imposed. At a low reduced"),
    ("## Inputs and scope\n\n",
     "## Inputs and scope\n\n* **Provenance of (3).** The preliminary deletion uses\n  Note 53, Corollary 2, hence the upstream Lean\n  [marked-row estimate](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/ShortWindowScales.lean#L1569-L1592).\n  The [Chowla inputs](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/ShortWindowScales.lean#L1394-L1396)\n  include a [major-arc bilinear estimate](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/ChowlaMajorArcBilinearForm.lean#L2549-L2556)\n  using the [primitive Dirichlet critical-line theorem](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/ChowlaMajorArcRoughMoebius.lean#L6-L22).\n  This is the [migrated source](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/lakefile.toml#L34-L41)\n  of [Levent Alpöge with Claude](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L1-L22),\n  via the theorem New.grh. We cite, not rebuild, that\n  dependency. Separately the unfiltered comparison uses\n  the classical Vinogradov–Korobov zeta estimate via\n  Note 52. Neither the marked-row estimate nor the\n  critical-line theorem is used to prove (4) for a\n  given unmarked set or to prove (6), (8) and (19).\n"),
]
for earlier, clarified in edits:
    assert text.count(clarified) == 1
    text = text.replace(clarified, earlier, 1)
assert sha256(text.encode()).hexdigest() == "0fb8d0ea806215ddd229c5f279c9aa1aa7af36b49f1c28ca67348301a29134fa"


@lru_cache(None)
def ds(n):
    small = tuple(d for d in range(1, isqrt(n)+1) if n % d == 0)
    return small + tuple(n//d for d in small[::-1] if d*d != n)


@lru_cache(None)
def mu(n):
    if n == 1:
        return 1
    return -sum(mu(d) for d in ds(n) if d < n)


@lru_cache(None)
def phi(n):
    return sum(d*mu(n//d) for d in ds(n))


@lru_cache(None)
def prim_count(n):
    return sum(phi(d)*mu(n//d) for d in ds(n))


@lru_cache(None)
def ram(s, h):
    return sum(d*mu(s//d) for d in ds(gcd(s, h)))


# Selberg weights and periodic mean b_f in (12), all exact.
sieve_tests = 0
for D in [1, 2, 3, 5, 10, 20, 40, 75]:
    B = sum(Q(mu(r)**2, phi(r)) for r in range(1, D+1))
    lam = [Q(0)] + [
        d*sum(Q(mu(r//d)*mu(r), phi(r)*B) for r in range(d, D+1, d))
        for d in range(1, D+1)
    ]
    assert lam[1] == 1
    assert all(abs(lam[d]) <= Q(d, phi(d)) for d in range(1, D+1))
    by_lcm = {}
    for d in range(1, D+1):
        for e in range(1, D+1):
            t = lcm(d, e)
            by_lcm[t] = by_lcm.get(t, Q(0)) + lam[d]*lam[e]/t
    assert sum(by_lcm.values()) == 1/B
    for f in range(1, 151):
        b = Q(phi(f), f)*sum(a for t, a in by_lcm.items() if gcd(f, t) == 1)
        assert 0 <= b <= 1/B
        sieve_tests += 1

# Orthogonal projection on functions factoring through U(d), d | s.
# For e(r/s), squared norm = sum_{h in kernel} c_s(h-1) / (phi(s) * #kernel).
# Mobius inversion gives the energy at primitive conductor f. Compare
# with the individual Gauss factor in (15), squared and summed.
gauss_tests = pair_tests = 0
for s in range(1, 301):
    units = [h for h in range(1, s+1) if gcd(h, s) == 1]
    proj = {}
    for d in ds(s):
        kernel = [h for h in units if (h-1) % d == 0]
        proj[d] = Q(sum(ram(s, h-1) for h in kernel), phi(s)*len(kernel))
    assert proj[s] == 1
    for f in ds(s):
        m = s//f
        primitive = sum(mu(f//d)*proj[d] for d in ds(f))
        expected = (Q(prim_count(f)*f, phi(s)**2)
                    if gcd(m, f) == 1 and mu(m) else Q(0))
        assert primitive == expected
        gauss_tests += 1
        # Potential nonzero conductor pairs from the two lcm tests.
        for r0 in ds(s):
            partners = [d for d in ds(s) if lcm(d, r0) % f == 0
                        and lcm(f, r0) % d == 0]
            assert len(partners) <= len(ds(r0))**2
            assert all(r0 % (d//gcd(d, f)) == 0
                       and r0 % (f//gcd(d, f)) == 0 for d in partners)
            pair_tests += 1

nu = Q(1, 1000)
# Strict margins, with fixed logarithmic powers omitted.
assert 2*Q(1, 100) + Q(1, 2) + nu < Q(53, 100)
assert Q(53, 100) + Q(1, 50) < Q(2, 3)
assert 1+nu < Q(5, 4) and 10*nu < Q(1, 50)
assert 2*(Q(1, 4) - Q(1, 30)) > Q(1, 3)
print("PASS: source and exponent margins;",
      sieve_tests, "sieve means;", gauss_tests, "primitive projections;",
      pair_tests, "conductor degree checks.")
