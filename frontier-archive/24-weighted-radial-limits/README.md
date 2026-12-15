# Global weights and fractional corrections in a Putinar hierarchy

[English paper (PDF)](WeightedRadialLimits.pdf) · [LaTeX](WeightedRadialLimits.tex) · [中文导读](WeightedRadialGuide.pdf) · [Archive index](../README.md)

For the simplex radial family in [No. 22](../22-radial-root-criterion/), the paper determines the exact large-order root cutoff with fixed normalized $P>0$, $W\ge0$ on $[0,1]$ and $W(1)>0$, without imposing a sign condition outside the interval. The minimum correction to $Wq$ by a multiple of $P$ has quartic leading order. Its next coefficient depends on an integral of the weight over the entire interval. An interior zero of multiplicity $2m\ge6$ in $W$ gives a fractional correction of order $n^{-5-2/m}$: for example $4xy(1-2(x+y))^6$ gives $1/(4n^4)+4/n^5-2/n^{17/3}+o(n^{-17/3})$ at odd whole degrees. The paper also gives exact common-weight and affine-weight formulas. It does not treat weights vanishing at $h=1$ or arbitrary multivariate objectives.

OpenAI AI systems contributed to the mathematical arguments, drafting and two separate internal checks of the proof components. This is a paper proof, not Lean validation or journal peer review. The optional Python checker below tests the finite spectral and multiplicity identities, not the analytic arguments.

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B check_examples.py
~~~

The checker needs only the Python 3 standard library. Build the English and Chinese LaTeX sources twice with XeLaTeX and shell escape disabled in a separate directory. The guide requires Noto Sans and Noto Serif CJK SC.
