# Prior work and search notes

Research check: 14 December 2026. This records the comparison and a reproducible search trail, not a guarantee of priority.

## What is being compared

Fix $L\ge100$, $5\nmid L$. This note targets an upper bound on the ordinary Turán density of the five-uniform tight cycle, and a matching upper bound on the ordered edge probability when even homomorphisms are forbidden. “Matching” refers to the two upper bounds, not to a lower bound. The asymptotic densities of the two avoidance conditions agree by the standard vertex-duplication argument; their exact finite extrema need not agree.

The reference point is [Maya Sankar, *The Turán density of 4-uniform tight cycles*](https://doi.org/10.19086/aic.2026.4), Advances in Combinatorics 2026:4; see [arXiv v3, §7.2, Fig. 8 and Conjecture 7.4, pp. 46–47](https://arxiv.org/pdf/2411.01782v3#page=46). Evaluating her iterated construction at a first-part ratio of 0.6482 gives a lower bound strictly exceeding 0.49614105. Our upper bound of 0.4983262205 does **not** settle Conjecture 7.4 for r = 5.

## Direct precedents

1. [Kamčev, Letzter and Pokrovskiy](https://arxiv.org/abs/2209.08134) determine the ordinary density for long three-uniform tight cycles not divisible by three. The iterated construction and a coloring approach are precedents; the edge size here is different.
2. [Sankar](https://arxiv.org/pdf/2411.01782v3) proves the long four-uniform result. Proposition 2.3 is the length transfer L ↦ sL + rt, Theorem 3.2 develops the general coloring framework via tight connectivity and permutations for whole residue families, and §§5–6 give a link and stability analysis, with the four-uniform finite conclusion in Corollary 6.2. The constructions, the tight-walk perspective and length transfer should not be credited to this manuscript. A classification of graphs avoiding a whole residue family does not itself bound their ordinary density at five, or give the extremizers for a single prescribed length.
3. [Ma and Rong](https://arxiv.org/abs/2512.23011), [Balogh, Luo and Sankar](https://arxiv.org/abs/2602.18398) and related results on the **minimum codegree** threshold concern a lower bound on the number of completions of every (r−1)-set. Even an identically stated numerical threshold or parity split there does not imply an upper bound for hosts with large **average** density. A large dense component with an isolated vertex already distinguishes the hypotheses.
4. [Lamaison, Sun and Zhou](https://arxiv.org/abs/2612.14943) study **uniform** Turán density with tests against the clique sets of (r−2)-graphs. This is another stronger requirement on the host, not the ordinary density problem. A tight **five-cycle** in the three-uniform literature has five vertices, not edges of size five.
5. The use of conditional squares is in the spirit of [Razborov's flag algebras](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/flag-algebras/56DA1073B314D02783F7A4E074EAE6E5).

The ingredients proposed here are the specific seven-position inequality for two sizes of minority marks and the short triangle-exchange test that permits independent mark choices at different cores. No exact extremizer classification is proposed. The explicit quantitative transfer in the Lean source is included for reproducibility and is not a claim of a new general transfer principle.

## Search trail

The checks covered indexed arXiv papers and references, public seminar abstracts including [Harvard](https://www.math.harvard.edu/event/turan-problems-for-tight-cycles/), [UMass Amherst](https://www.umass.edu/mathematics-statistics/events/maya-sankar-ias-turan-problems-tight-cycles), [Rutgers DIMACS](https://dimacs.rutgers.edu/dimacsevents/seminar-details/the-tur-n-density-of-tight-cy) and [IBS](https://dimag.ibs.re.kr/event/2026-12-08/), the [MathDB entry](https://mathdb.com/p/365654/higher-uniformity-extremal-construction-conjecture-for-tight), public GitHub code, indexed MathOverflow and OEIS pages, and local Mathlib source at commit [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). MathDB status is only a lead, not an authority on priority; an integer-sequence index is also of limited use here.

Representative search strings, with and without accents:

- “tight cycles” “oddly bipartite”, “Conjecture 7.4” “tight cycles”, “Sankar” “tight cycles” “hom-free”
- “5-uniform tight cycles” density, “tight cycles” “0.498”, “tight cycles” “0.496” iterated construction
- “tight cycles” parity codegree, “tight cycles” uniform density, “homomorphically avoid” colorings permutations, “tight cycles” odd length seminar 2026
- GitHub: “Turán density” “tight cycle”, “Sankar” “tight cycles”; Mathlib: tightCycle, TuranDensity, oddly bipartite

We did not locate an earlier statement or proof of the same five-uniform sub-half ordinary-density bound in the sources searched. This negative finding is limited by indexing, the date, terminology, and unreleased or inaccessible work. It is not evidence of peer review.
