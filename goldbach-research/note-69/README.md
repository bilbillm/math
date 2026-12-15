# 用两个算术和式比较原积分 / Two arithmetic comparisons for B22

[一页中文导读](ArithmeticBridge-Guide-CN.pdf) · [English paper](ArithmeticBridge.pdf) · [TeX](ArithmeticBridge.tex) · [Frozen proof](ArithmeticBridge-69.md)

第 68 稿只处理了三个最大公因数不全相等的情况。这次两种改写都包括 $(1,1,1)$ 等全部组，保留原来的删弧半径、物理截断和零偏移。

* **先各自减去基准。** 原来的双冯·曼戈尔特权积分 $T$ 近似于 $C+D^\partial$。$C$ 是两侧真素数权各减去显式 Ramanujan 模型后的卷积，$D^\partial$ 补上端点差异。这种改写适用于公式 (4) 的一般记录，包括第 61 稿的振幅筛选。
* **直接数真素数对。** 对原短 Möbius 权，可把 $T$ 改写为 $P-B-M$ 加一项误差。$P$ 数满足 $ap+bq=n$ 的真素数对并赋予对数权，$B$ 是第 68 稿的删弧修正。$M$ 只用普通的一维素数和与局部因子。可以要求两侧都未标记，但不能任意按标签筛选实际振幅。

**降到平方根量级的是改写误差的均方根，而不是原积分，也不是右侧和式。** 这两种改写仍需处理正负相消的问题。没有解出整个 B22，也不包括另一种 Vaughan 长权重。

## Exact scope

Write $\mathcal V$ for the squared norm (4) with absolute summation between all three-gcd classes, and quadratic variation over disjoint boxes within each class. For each fixed $\epsilon>0$:

* Theorem 1 gives $\mathcal V(T-C-D^\partial)\ll_\epsilon N^{2+\epsilon}$ for the general record lists.
* Theorem 2 gives $\mathcal V(P-T-B-M)\ll_\epsilon N^{2+\epsilon}$ for the **structured** short weights in §1. At each target, class and side the cutoffs and occupancy tests are common across labels. Cutoffs may depend on the divisor position. The prime intervals and the bounded function of their occupancy bits may vary with target, class and side. This does not grant arbitrary label-dependent weights, records or nonlinear amplitude clipping.
* For each target, even with general lists chosen anew, both $Z_n(T-C-D^\partial)$ and $Z_n(P-T-B)$ are $O_\epsilon(N^{5/6+\epsilon})$. In this last comparison $M$ can be omitted; that is not asserted for the squared estimate. The terms $D^\partial$ and $M$ individually cost $O_\epsilon(N^{2/3+\epsilon})$ pointwise in this norm.

A bound for the **difference** is not a bound for either quantity compared. In particular the pointwise problem remains for the centered convolution. Neither the numerical exponent for ordinary Goldbach nor a count of even numbers without representations is improved here.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 64r1](../note-64/), [Note 65](../note-65/), [Note 66](../note-66/) and [Note 68](../note-68/) supply the local bounds, Fourier transfer, class convention and endpoint argument. See §9 for frozen source hashes, and [Note 61](../note-61/) for marking and actual clipping.
* [A. D. Droll, 2611.01394v1, §2.2 and Lemma 2.3(3)](https://hexagonmath.org/pdf/2611.01394v1#page=7) already uses the cubic-root Ramanujan model at formal label one and its self-convolution; [Lemma 3.1](https://hexagonmath.org/pdf/2611.01394v1#page=10) gives the ordinary centered convolution comparison at the $5/6$ scale up to logarithms. Centering itself is not new. The scope here is the signed, weighted, moving B22 integral with its exact class and box norms.
* Related but different: [Y. Li on cofactor projections](https://hexagonmath.org/pdf/2612.02050v1) for a fixed sum and [T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang on the ordinary binary Goldbach mean square](https://hexagonmath.org/pdf/2612.01454v1).

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_arithmetic_bridge.py
pdflatex -no-shell-escape -halt-on-error ArithmeticBridge.tex
pdflatex -no-shell-escape -halt-on-error ArithmeticBridge.tex
~~~

The standard-library script tests finite positive-prefix convolution identities, prime-power local factors and full rational grid counts, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
