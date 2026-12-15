# 哪些公因数组更容易估计？ / Target-divisor classes in B22

[一页中文导读](DivisorProjection-Guide-CN.pdf) · [English paper](DivisorProjection.pdf) · [TeX](DivisorProjection.tex) · [Frozen proof](DivisorProjection-65.md)

对同一个目标数 $n$，用两个短因子各自与 $n$ 的最大公因数 $d=(a,n),e=(b,n)$ 分组。每组仍按原来的正负号相加。**不同组之间，即使不给正负抵消的机会，也能估计总误差。** 先按组取大小、相加，再对每个目标的结果平方，最后从 $N$ 加到 $2N$。

* 只看 $d\ne e$，平方和至多为 $O_\epsilon(N^{7/3+\epsilon})$。与 $19/8$ 相比，主指数相差 $1/24$。
* 保留全部组，在规定的分离条件下，仍有第 64 稿的额外节省。这次也可直接处理第 61 稿同时使用的素数标记和实际权重上限。关键是固定 $d$ 后，若素数 $p$ 整除 $a$，则判断 $p$ 是否整除 $n$ 只需检查 $d$。
* **范围：** $7/3$ 不覆盖 $(1,1)$ 等相同组；没有按第三个公因数 $(a,b)$ 进一步拆分。总量界不保证每个偶数都成立。结果针对两种带符号深弧积分，不是通常哥德巴赫猜想的例外数新纪录。

## Exact scope

For each target and each exact pair of gcds, take the supremum of the $\ell^2$ norm over a disjoint family of boxes. Add these norms in $\ell^1$ across the gcd classes, then square and sum over the **closed** interval $N\le n\le 2N$. The bounds apply to the record, spacing and interval hypotheses of §1, with the physical cutoffs and zero offset of (1). They do not permit absolute summation over individual label pairs.

* Theorem 1, (2): the unequal classes cost $O_\epsilon(N^{7/3+\epsilon})$ in this squared norm. The cancellation is an exact Möbius identity for the common lcm projection, not an assumed distribution of signs.
* With the separation in (4), all classes cost $O(N^{19/8}\exp(-L^{3/50}/4)L^C)$, $L=1+\log N$. This includes the two **clipped deep** sums in [Note 61](../note-61/) by direct encoding, not by invoking its pointwise deletion theorem or error. The stronger off-diagonal exponent does not extend here to the whole sum.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* **[S]** [Note 64, revision 1](../note-64/), frozen Markdown SHA-256 `2c2f6b3887f8f5cf7169311820fed71a617b3721709a86c8c5ccc4683c47059f`, supplies the analytic estimates and box transfer. For the underlying lattice method see [Zhou, Zou, Yang, Miao and Yang, Lemma 3.2](https://hexagonmath.org/pdf/2612.01454v1#page=11).
* Note 52 addresses a different, pointwise three-gcd screen. The present argument concerns the two target gcds; it retains more arithmetic tests than [S]. Upstream tasks: [bilateral split, PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933) and [separated mean square, PR 9996](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9996).

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_divisor_projection.py
pdflatex -no-shell-escape -halt-on-error DivisorProjection.tex
pdflatex -no-shell-escape -halt-on-error DivisorProjection.tex
~~~

The standard-library script tests finite arithmetic identities and multiplicity bounds, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
