# 分离条件怎样减小误差平方和 / A scale-weighted mean square for B22

[一页中文导读](ScaleMoment-Guide-CN.pdf) · [English paper](ScaleMoment.pdf) · [TeX](ScaleMoment.tex) · [Frozen proof, revision 1](ScaleMoment-64r1.md)

把每个目标数对应的误差平方，再加起来。这样可以限制大误差的总量，但不能保证某个指定的偶数没有大误差。原题还要求两个短因子一大一小。这次把每一对因子的实际大小保留到最后，才用这条分离规则，因而对原始分离项和双余项得到了更小的平方和上界。这里用到外部狄利克雷临界线定理 [D]。

新界比 $N^{19/8}$ 除以任何固定次幂的对数还小，但没有把 $19/8$ 降到另一个更小的固定指数。这不是通常哥德巴赫猜想的新例外数纪录。

## Exact scope

Let $L=1+\log N$. The notation $\preceq$ permits a factor $L^C$ for a fixed $C$, never an arbitrary $N^\epsilon$. For all integers in the **closed** range from $N$ to $2N$, equation (4) gives the sums, not the averages,

$$
\sum_{N\le n\le 2N} (|F(n)|^2+|V(n)|^2)
\preceq N^{19/8}\exp(-L^{3/50}/4),
\qquad
\sum_{N\le n\le 2N}|B_0(n)|^2\preceq N^{19/8}.
$$

Here $F,V$ use the separated short labels and, respectively, two von Mangoldt or two bilateral Vaughan long weights. $B_0$ uses the complementary balanced labels with two von Mangoldt weights. The deep-arc integral, both moving physical cutoffs, the zero offset, strict separation and both strict Vaughan truncations are retained. The bounds concern **signed coefficients**, not absolute majorants or the full physical convolution.

* Before separation, labels on scales $A,B_1$ give an unweighted bound $\preceq N^{5/2}(AB_1)^{-1/4}$, down to $N^{7/3}$ times a fixed power of $L$ when both labels are comparable to $N^{1/3}$.
* Theorem 1 allows the weight $(ab)^{1/8}$ inside the signed sum, or the factor $m_n(B)^{1/4}$ outside its squared modulus, where $m_n(B)$ is the least product admitted in the box. It bounds the sum of squares over disjoint boxes chosen separately for each target, not the sum of absolute values.
* Boxes apply to sums of separate label records, with the interval, spacing and coefficient hypotheses of §1. This includes full short-weight amplitude tests by subdivision. It is not a theorem for arbitrary target-dependent masks, in particular not the marking condition $p\nmid n$ from [Note 61](../note-61/).
* Two reading details: in (22) for the short case $P<A$, use the trivial uniform bound from §2 rather than the large-$P$ estimate (7). The dual coefficients in §6 have **one global** normalization over all targets and all boxes together.

## Inputs and related work

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* **[Z]** [Zhou, Zou, Yang, Miao and Yang, §2, Lemma 3.2 and (3.7)](https://hexagonmath.org/pdf/2612.01454v1#page=11) give the classical fourth-moment lattice method and an explicit short-factor gain. The present contribution is the logarithmic bookkeeping and scale-weighted variation for the signed B22 integrals with both moving cutoffs. No new classical lattice or Goldbach exponent is claimed.
* Earlier project drafts 24r1 §§6–7 (moving masks), 30 §§3–5 (B22 mean square with an arbitrary small power loss), 37 §§2–3 (box multiplier) and [63](../note-63/) equations (5)–(11) (character estimate). See also the upstream [bilateral split](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933) and [separated mean-square task](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9996).

## Review and reproduction

AI-assisted paper draft. Revision 1 states the global dual normalization explicitly. Two independent AI paper reviews passed on this exact Markdown revision. This is not journal peer review, a Lean proof of the application, an official submission or a points award. The all-target signed estimate and Goldbach remain open here.

`2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f`

Run from this directory, checking hashes before rebuilding:

```sh
sha256sum -c SHA256SUMS
python3 check_scale_moment.py
pdflatex -halt-on-error ScaleMoment.tex
pdflatex -halt-on-error ScaleMoment.tex
```

The standard-library script checks the frozen proof hash, small frequency partitions and denominator identities, a rational grid of scale exponents, and finite examples of globally normalized mixed differences. It does not verify the analytic estimates. Regenerated PDF bytes can vary with the local TeX installation.
