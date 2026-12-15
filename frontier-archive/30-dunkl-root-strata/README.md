# Dunkl limits at all root strata of the real-root coefficient body

[English paper (PDF)](DunklQuotient.pdf) · [LaTeX](DunklQuotient.tex) · [中文导读](DunklQuotientGuide.pdf) · [Archive index](../README.md)

A positive density measured in polynomial coefficient coordinates lifts to a root density with a Vandermonde zero at collisions. This paper determines the full local polynomial kernel even there, including all mixed root clusters and interval endpoints. The input is a Bernstein–Markov measure with the stated local Vandermonde–Jacobi lift, nonnegative Dunkl multiplicities and fixed dimension; it includes arbitrary positive continuous local coefficient-Lebesgue densities. The finite cubature/reproducing formulas for special classical weights and geometric Dunkl Paley–Wiener theory are credited in the paper.

The proof received two independent internal mathematical checks with OpenAI AI systems. No full Lean formalization or external peer review is claimed. The standard-library program checks rational d=2 moments in root and coefficient coordinates and evaluates several finite kernels, not the local asymptotics.

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B check_examples.py
~~~

Build each TeX file twice with XeLaTeX and shell escape disabled in a separate directory. The Chinese guide uses Noto CJK SC.
