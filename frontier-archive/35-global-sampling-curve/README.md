# The global density–stability curve for polynomial sampling

[English paper (PDF)](GlobalSamplingCurve.pdf) · [LaTeX](GlobalSamplingCurve.tex) · [中文导读](GlobalSamplingCurveGuide.pdf) · [Archive index](../README.md)

For every fixed finite **limiting** squared-norm condition-number cap, the optimal asymptotic positive-weight polynomial node ratio is the equilibrium average of the local relative Paley–Wiener sampling density. The optimal count is achievable through all degrees, and equality determines the limiting node distribution. The theorem works for compact real L-regular supports with nonempty interior, zero boundary equilibrium mass, a fixed lower convex degree body, and the stated Bernstein–Markov and interior-density conditions. The boundary mass condition is automatic for convex bodies even when the measured weight itself charges the boundary.

[Huang, arXiv:2612.22017v1, Proposition 2.2](https://arxiv.org/html/2612.22017v1#S2.SS2) already establishes the entire fixed-spectrum window and stationary optimization used here. The new statement is the global polynomial matching and measure, including condition one from [Huang's earlier Further Problem 3](https://arxiv.org/html/2611.25844v4#S21.SS0.SSS0.Px3). His §§11–12, §15 and §20 are credited for the original localization/assembly and bounds. The exact disk ratio cited in the paper follows by combining prior results; no new planar packing theorem is claimed. No finite-degree exactness, moment-exact cubature, or new calculation of the general local optimum is asserted.

AI-assisted paper proof, two internal independent mathematical checks, no external peer review and **no Lean proof of this paper**. The separately labeled [Lean mask](../extras/33-polynomial-mask-lean/) pertains only to a finite algebraic input of No. 33.

For file integrity use `sha256sum -c SHA256SUMS`. Build the two TeX sources twice in a separate directory with XeLaTeX and shell escape disabled. The Chinese guide uses Noto CJK SC.
