# Sharp weighted product shifts on simplices

[English paper (PDF)](WeightedSimplexProducts.pdf) · [LaTeX](WeightedSimplexProducts.tex) · [中文导读](WeightedSimplexGuide.pdf) · [Archive index](../README.md)

For a product of selected barycentric coordinates, multiplied by an arbitrary fixed positive polynomial, the leading Putinar correction is an explicit maximum of weighted ratios on codimension-two faces. The positive correction profile can also be nonconstant. The paper gives the leading limit, not exact finite values for the weighted simplex family.

For the radial family of [No. 22](../22-radial-root-criterion/), a fixed weight with a terminal zero of multiplicity at least two still has the exact eventual root cutoff, with fractional corrections in the stated cases. A simple terminal zero defeats the particular radial lift; the paper proves true infeasibility of the spectral candidate for an open triangle subclass with a larger competing corner, not for all simple-zero data. This extends [No. 24](../24-weighted-radial-limits/), which excludes terminal zeros.

OpenAI AI systems contributed to the research, drafting and separate internal mathematical checks. Both main components were separately checked. This is a paper proof, not Lean validation or external peer review. An optional Python standard-library example check is included; it is not a checker of the general theorem.

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B check_examples.py
~~~

Build the TeX files twice with XeLaTeX, shell escape disabled, and a fresh build directory. The Chinese guide uses Noto CJK SC.
