# Local Paley–Wiener limits beyond convexity

[English paper (PDF)](RegularNonconvexBulk.pdf) · [LaTeX](RegularNonconvexBulk.tex) · [中文导读与术语卡](RegularNonconvexBulkGuide.pdf) · [Archive index](../README.md)

**Statement.** Every real \(L\)-regular compact set with nonempty interior has the stated exact microscopic polynomial evaluation kernel in its interior, for any fixed lower convex degree body and Bernstein–Markov measure with positive continuous local density. Its frequency body is the dual of the Baran directional norm formed by the **whole** support. Local polynomial translation with an exponentially flat mask replaces global convex contractions; small relative degree slack makes the diagonal comparison possible.

**What this resolves.** The local spectral-geometry part of [Huang's Further Problem 2, arXiv:2611.25844v4](https://arxiv.org/html/2611.25844v4#S21.SS0.SSS0.Px2). Huang already proved the complete convex-body theorem, including nonsymmetric convex bodies and lower convex degree sets, in §§19.1–19.3. The paper does not settle the separately asked sampling question, hard-edge/boundary scales, or irregular supports.

**Prior inputs.** The weak trace measure uses Bayraktar–Bloom–Levenberg [Corollary 6.3](https://arxiv.org/pdf/1612.04677v1), and Baran's local density formula is quoted as [Proposition 4.4](https://arxiv.org/pdf/0705.1095v1#page=20). The argument retains Huang's Hilbert-space saturation method after the new local comparison. For further distinction, [Finski v2](https://arxiv.org/abs/2508.03416v2) concerns macroscopic weak off-diagonal Bergman measures, [Marinescu–Vu](https://arxiv.org/abs/2210.11031) proves kernel growth in piecewise-smooth settings, and [Lasserre](https://arxiv.org/abs/2301.11072v1) uses a modified average evaluation functional. None of those comparisons is a claim of exhaustive priority.

AI-assisted paper proof, two internal mathematical checks; not full Lean formalization or external peer review. The glossary and interval calculation in the Chinese PDF are explanatory, not new theorems.

~~~bash
sha256sum -c SHA256SUMS
~~~

To build the PDFs, run XeLaTeX twice on each TeX source in a separate build directory, with shell escape disabled. The Chinese guide uses Noto CJK SC.
