# 四个素数与 B22 的均方上界 / A prime corner for the full B22 mean square

[一页中文导读](PrimeCorner-Guide-CN.pdf) · [English paper](PrimeCorner.pdf) · [TeX](PrimeCorner.tex) · [Frozen proof, revision 1](PrimeCorner-79r1.md)

要把三套原始分离积分的平方和上界从 $19/8$ 再降低一个固定的幂次，只需攻克一道四素数计数题。反过来，任何一套原积分有了这种改进，四素数计数题也能获得这种改进。

新模型只数 $ap+b\ell=n$，四个因子都是素数。两个短素数 $a,b$ 都在 $n^{1/4}$ 和 $n^{1/4+\kappa}$ 之间，保留原来的严格分离条件。正的 $\kappa$ 可以取得任意小，但需要先固定，不能随 $n$ 缩小。计数时要用长素数的对数作权重，还要减去公式 (2) 的预测值，其中与短素数相关的局部修正不能随意删去。

**严格小于 $19/8$ 的是替换误差的平方和指数。** 四素数偏差本身仍未解决，所以三套原积分的平方和上界还没有突破 $19/8$。

## Exact scope

For every fixed $0<\kappa\le 1/12$ there exists $\delta(\kappa)>0$ such that, for each of the complete original separated sums $X_{ij}$ in (1),

$$\sum_{N\le n\le 2N}|X_{ij}(n)-G_\kappa(n)|^2 \ll_\kappa N^{19/8-\delta(\kappa)}.$$

The comparison holds on all targets, hence also on even targets. The equivalence concerns **existence** of a fixed power saving over $19/8$, not equality of savings. No numerical value for $\delta$ is claimed. It is neither a pointwise equivalence nor an estimate at the $7/3$ scale of the contrast in [Note 78](../note-78/). No assertion here solves B22 or ordinary Goldbach.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Z] T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang, [Sections 3–6](https://hexagonmath.org/pdf/2612.01454v1#page=10), supply the lattice argument, prime extraction, graph exchange, lift and plane method for the ordinary problem. Here the actual short label forces a different grouping at equality. Section 5 also uses paths of length three, and §§6–7 handle two successive prime dilations jointly when single-stage repeated-image deletion has no power margin.
* [Note 64r1](../note-64/) supplies weighted local estimates, the earlier upper bound and the moving-cut transfer. [Note 69](../note-69/) supplies the structured arithmetic comparison. Section 10 states the exact frozen source hashes. The earlier Note 32 used fixed inverse-log thresholds outside an exceptional set and a different main term.
* Related but distinct questions are studied by N. Evans in [Correlations of almost primes](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/correlations-of-almost-primes/08F8E4E4C36F68ED6DDA373CCAF7A221) and by Y. Li in [Cofactor projections](https://hexagonmath.org/2612.02050v1).

## Reproduction and status

Revision 1 uses enlarged Dirichlet approximation budgets in §§4 and 6. The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_prime_corner.py
pdflatex -no-shell-escape -halt-on-error PrimeCorner.tex
pdflatex -no-shell-escape -halt-on-error PrimeCorner.tex
~~~

The standard-library script checks finite sieve identities, local prime factors, graph margins, joint exponent arithmetic and the coprime determinant calculation, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
