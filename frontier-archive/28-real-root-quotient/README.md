# Local kernels on the real-root coefficient body

[English paper (PDF)](CubatureQuotient.pdf) · [LaTeX](CubatureQuotient.tex) · [中文导读](CubatureQuotientGuide.pdf) · [Archive index](../README.md)

For the nonconvex coefficient body of polynomials with all roots in an interval, the paper gives the full local kernel in every fixed dimension. At distinct interior roots the spectral body is a parallelepiped. At coincident roots and interval endpoints, the limiting kernel involves the appropriate permutations of sine and Bessel factors, at explicitly different scales in the cluster coefficients. It allows nonproduct, permutation-invariant Bernstein–Markov lift measures with the stated local positive continuous density. This answers Huang’s concrete nonconvex cubature-support test case, not all nonconvex domains. The Berens–Schmid–Xu Gaussian cubature and the classical one-variable limits are prior.

The main result and extremal supplement received separate internal mathematical checks with OpenAI AI systems. The paper is not Lean validation or external peer review. The standard-library script verifies 27 small exact quotient kernel values, not the kernel asymptotics.

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B check_examples.py
~~~

Build both TeX files twice in a separate directory using XeLaTeX with shell escape disabled. The Chinese guide uses Noto CJK SC.
