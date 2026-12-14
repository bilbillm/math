# What was already known, and what is being compared

Literature check: **14 December 2026**. This is an account of the comparisons behind the [manuscript](paper/AdditiveError.pdf), not a certification of priority.

The test throughout is against **all finite simple** $r$-uniform hosts with positive edge density. Both $p=r!|E(H)|/|V(H)|^r$ and the tight-cycle homomorphism density $t$ use uniform sampling **with replacement**. Write $n=rq$, $r\ge3$, $q\ge2$. The parameter is the supremum of the attained exponents $t=p^s$, as in [H. Lee, Definition 1.2](https://arxiv.org/pdf/2509.08680v2#page=2).

## Upper estimates

* [H. Lee, Theorem 2.2](https://arxiv.org/pdf/2509.08680v2#page=5) gives $s\le7q$ for triples. [Conjecture 6.1](https://arxiv.org/pdf/2509.08680v2#page=19) asks for $s/q\to3$, and Conjecture 6.2 asks for a linear bound in higher uniformity. Neither asks that $s-n$ be bounded, nor that it stay away from zero. The general embedding result of [Conlon, Fox and Sudakov, Theorem 3](https://arxiv.org/pdf/0710.0027v2#page=5) also implies a coarse linear bound by sampling and tensor powers; see §5 of our [previous manuscript](https://github.com/bilbillm/math/blob/d59fa9b37dadf3b29efb40270b7c66ab37b44b4b/004-tight-cycles/paper/TightCycles.pdf) for the inference.
* [Previous version of this project](https://github.com/bilbillm/math/tree/d59fa9b37dadf3b29efb40270b7c66ab37b44b4b/004-tight-cycles): $0<s-n=O_r(\sqrt q)$, giving the leading term and, for triples, Lee 6.1. It already uses complete boxes, two-way access, removal of rare pairs by averaging, and tensor powers. The new upper argument keeps that architecture. The new steps are a scale-dependent bonus for small projections, independent stopping phases of the two scans to use the same coordinate, and an access estimate with a factor $(a/\mu(A))^{2r}$ that telescopes. These yield $s-n\le\max(3^r,r+(10r+1)2^r)$ for every $q\ge2$. This is a statement about growth in $q$, not the best numerical bound at each length.

## Strict failure is not the new lower bound

* [Conlon, J. Lee and Sidorenko (CLS), Theorem 1.5](https://arxiv.org/pdf/2307.04588v2#page=3) covers all triples and the length-$2r$ case in odd uniformity. See [Proposition 3.2](https://arxiv.org/pdf/2307.04588v2#page=5) for the signed perturbation approach, [Lemma 3.6](https://arxiv.org/pdf/2307.04588v2#page=6) for the coefficients and [Theorem 3.3's proof](https://arxiv.org/pdf/2307.04588v2#page=7) for the triple case. The [correction](https://doi.org/10.1093/imrn/rnae131) addresses a graphon definition.
* [Conlon, J. Lee and Versteegen, Theorem 1.5 and §3](https://arxiv.org/pdf/2404.17467v1#page=3) covers all odd uniformities. In [Proposition 3.7](https://arxiv.org/pdf/2404.17467v1#page=8), a random tournament produces a ratio asymptotic to **two**, then non-positivity is used. The ratio in our long-cycle construction is **below one** by an amount independent of length. The [end of §3](https://arxiv.org/pdf/2404.17467v1#page=11) gives a route in even uniformity through the positive graph conjecture. D. Conlon and J. Lee's proof of that conjecture was announced in an [IBS seminar](https://dimag.ibs.re.kr/event/2026-11-17/) ([report](https://dimag.ibs.re.kr/2026/joonkyung-lee-2026-seminar/)). We treat this as an announcement, not as a proof checked here. See the [earlier comparison](../004-tight-cycles/PRIOR-ART.md) for the reduction.
* The earlier project proves strict failure at every admissible length by a tagged sign construction. We use that Lean theorem at finitely many short lengths, not the seminar announcement. Strict inequalities at each individual length do not imply a positive lower bound uniform in the length.

## The local rule and the counting identity

The basic local pattern (A) is not being claimed as new.

1. For triples it is the **cherry** of [Kamčev, Letzter and Pokrovskiy, §§2–3](https://arxiv.org/pdf/2209.08134v3#page=5): a pointer is a red pair directed away from its marked vertex, and a blank is blue. The third pair is blue and the other two arrows have a common tail.
2. In all uniformities, consistently choosing a distinguished vertex of each edge is a special case of the accordant oriented colourings of [Sankar, §3, Definition 3.3 and Theorem 3.4](https://arxiv.org/pdf/2411.01782v2#page=10). Use the natural action on $r$ points: a vertex of the shared face keeps its position; a chosen vertex not on that face has the missing position.
3. In uniformity four, [Lamaison, Sun and Zhou, (4.2) and Lemma 4.2](https://arxiv.org/pdf/2612.14943v1#page=9) give precisely the corresponding palette via the natural four-point action. Put the omitted vertex last, ordering the face increasingly. The position of the distinguished vertex is the pointer code, with four for blank. Their [Lemma 3.1](https://arxiv.org/pdf/2612.14943v1#page=7) also tracks the position of the largest vertex under a different rule. Their uniform Turán problem concerns the obstruction at **nonzero** residues. We count the **zero** residue, where taking (A) alone would give the ratio $r$, not a shortfall.
4. If the allowed pointer word has $rj$ jumps, the gaps between them are $1$ modulo $r$. For $j>0$, the cyclic tiling with $rj$ singletons and $q-j$ tiles of size $r$ has

$$
\frac{rq}{q+(r-1)j}\binom{q+(r-1)j}{rj}
$$

possibilities. At $j=0$ the formula gives the $r$ constant states. For $r=3$ these are **the same numbers** as the coefficients in CLS Lemma 3.6. We do not claim a new enumeration in that case. CLS use a signed polynomial in a small perturbation for strict failure at fixed length. Our numerator uses nonnegative weights $\beta^{rj}$, with $\beta$ of order $1/q$, and must be compared to $(1+\beta/r)^{rq}$ with a uniform margin. The exact identity is explanatory (Remark 4.2); the Lean proof instead uses an upper bound by encoding jumps per block.

The new lower estimate proposed here is obtained by mixing (A) with the all-blank pattern (B), choosing the rare rule with probability of order $1/q$ and using a second finite coin to keep the one-edge marginal fixed. The normalized weight of cyclic words drops below one by a constant depending only on $r$. Converting from injective placements to true finite simple hosts with all maps is part of the proof. This yields a **single** $c_r>0$ for **every** $q\ge2$, not a list of length-dependent improvements.

## Search scope

In addition to the [earlier search record](../004-tight-cycles/PRIOR-ART.md), searches covered combinations of “tight cycle(s)”, “Sidorenko exponent(s)”, “additive”, “gap”, “excess”, “sharp”, “homomorphism density”, “transfer matrix”, “products of projections”, “palette”, “tournament”, “accordant”, “non-Sidorenko”, the arXiv identifier 2509.08680, and the Lee conjecture numbers. The primary comparisons above include papers on neighbouring Turán questions rather than only papers indexed under Sidorenko. General and site-restricted searches included arXiv, MathOverflow, MathDB, Erdős Problems, Hexagon and OEIS. This is not an integer-sequence conjecture; the finite counting identity is not the issue of priority.

GitHub code searches included `"tight cycles" "Sidorenko exponent"`, `"non-Sidorenko" "tight cycles"` and `"sidExp" "tight_cycle"`. For example, the [AI-hard pilot notes](https://github.com/anantgupta2/AI-hard/blob/46ca6ad31e6f56c2f4b8de322b270e3d71aa4cc2/data/pilot/161/downstream.json#L346) mention earlier non-Sidorenko results. Text search in [Mathlib/Combinatorics at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics) for names containing Sidorenko or variants of tight cycle found no corresponding formal theorem.

We did not locate a prior statement or proof of the two-sided constant-order error in these checks. Search coverage and indexing are incomplete; the conclusion is not a priority guarantee, a peer review or an assessment of journal acceptance.
