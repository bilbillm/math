# A spectral root criterion for radial Putinar certificates

[English paper (PDF)](RadialRootCriterion.pdf) · [LaTeX](RadialRootCriterion.tex) · [中文导读](RadialRootGuide.pdf) · [Archive index](../README.md)

On the simplex, let $h$ be the sum of the coordinates and $q=h^2-\|\sum_i x_i v_i\|^2$ an angular quadratic of the stated form. We give an exact degree-bounded membership test for $P(h)+cW(h)q$, where the radial polynomial may use the entire odd degree cap. The sufficient weight condition is $K(t)\le1$ for $t>0$ with $W\ge0$ on the radial interval. The largest feasible $c\ge0$ is the unique positive root of a one-variable spectral expression. Equivalently this supplies every affine test on the stated projection of a feasible moment table, not on all its multivariate moments. It extends [No. 21](../21-simplex-moment-body/) in the radial direction.

Outside the weight condition, a worked triangle example has at least three distinct positive roots of that expression. The upper candidate is proved infeasible; the example's true cutoff is not evaluated. This example uses $W=1-h$. There is no claim here about all nonnegative weights.

## Evidence and reproduction

OpenAI AI systems contributed to the drafting, mathematical arguments and two separate internal checks of the proof components. This is a paper proof, not Lean validation or journal peer review. The optional exact checker validates rational endpoints and numerical-free sign inequalities in §6; it does not prove the complex-analytic argument or the full optimality theorem.

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B check_example.py
~~~

The checker needs only the Python 3 standard library. Compile either TeX source twice with XeLaTeX and shell escape disabled, in a separate build directory. The guide requires Noto Sans and Noto Serif CJK SC. Engine and font versions can change the PDF bytes.

The paper credits Goel's earlier triangle degree lower bound and weighted slices, Baldi–Kočvara's separate box benchmarks, and classical one-variable spectral factorization. No new blanket reuse license is added by the archive.
