# Uniform-norm local polynomial limits and the Bernstein gradient body

[English paper (PDF)](BernsteinBody.pdf) · [LaTeX](BernsteinBody.tex) · [中文导读](BernsteinBodyGuide.pdf) · [Archive index](../README.md)

This is a supplement to [No. 33](../33-regular-nonconvex-bulk/). On a compact real L-regular set with nonempty interior, the local limits of the sup-norm unit polynomial balls are exactly the unit ball of bounded entire functions in the dual Baran frequency body. The actual normalized gradient sets tend to the entire body in Hausdorff distance at each fixed interior point. In ordinary total degree this gives the equilibrium-density volume relation in [Révész's formulation of Baran's conjecture](https://www.renyi.hu/~revesz/anpolonmath.pdf#page=10).

The convex case is a corollary already derivable from [Huang v4](https://arxiv.org/html/2611.25844v4), Theorem 19.2 and the bounded mask in the proof of Theorem 20.1; his Theorem 6.1, equation (61), gives stronger strict-band uniform recovery on centrally symmetric convex bodies in total degree. [Totik](https://doi.org/10.1007/BF02392833), Theorems 3.2–3.3, already gives the univariate gradient interval. New scope: multivariate L-regular compacts, including nonconvex and disconnected sets. No general boundary, irregular support, or finite-degree exactness claim.

AI-assisted paper proof, twice independently checked internally; no complete Lean formalization or external peer review. For file integrity run `sha256sum -c SHA256SUMS` in this directory. Build the two TeX files twice in a separate directory with XeLaTeX and shell escape disabled. The Chinese guide uses Noto CJK SC.
