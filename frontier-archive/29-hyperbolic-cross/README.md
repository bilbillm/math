# Two microscopic scales for the polynomial hyperbolic cross

[English paper (PDF)](HyperbolicCross.pdf) · [LaTeX](HyperbolicCross.tex) · [中文导读](HyperbolicCrossGuide.pdf) · [Archive index](../README.md)

The degree indices obey \(\prod_i(k_i+1)\le T\) rather than a total-degree cutoff. At an interior point, the kernel normalized by the number of monomials tends to a simplex-volume profile in coordinatewise logarithmic scales. This part allows a globally comparable multiplier of a product reference density, continuous at the point. When all exponents are positive and sum to one, a smaller \(T\)-scale detects a conditional oscillatory integral, for the product reference only. The dyadic signed integrals sum absolutely, not the whole integrand. These limits answer a specific hyperbolic-cross case named in Huang's problems for further investigation, not a general nonhomothetic or sampling theorem.

The proof received two separate internal mathematical checks with OpenAI AI systems. This is neither full Lean verification nor external peer review. The standard-library script verifies small finite counting analogues and four exact continuum simplex volumes, not the kernel asymptotics.

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B check_examples.py
~~~

Build each TeX file twice in a separate directory using XeLaTeX with shell escape disabled. The Chinese guide uses Noto CJK SC.
