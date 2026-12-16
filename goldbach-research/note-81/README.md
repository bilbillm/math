# 等差数列上的哥德巴赫误差 / The Goldbach mean square on sparse progressions

[一页中文导读](Progressions-Guide-CN.pdf) · [English paper](Progressions.pdf) · [TeX](Progressions.tex) · [Frozen proof](Progressions-81.md)

例如，在 $N$ 到 $2N$ 之间，每隔 10 个数取一个，连续取不多于 $N^{0.99}$ 个。对取出的每个数，用它写成两项相加的加权得分减去理论预测，再把偏差平方。得分用标准冯·曼戈尔特权，素数幂也算在内。

对全段，Zhou 等人得到的平方和上界指数是 $19/8$，允许任意小的额外损失。**对这样抽出的任意一条等差数列，平方和上界的指数都比 $19/8$ 低一个固定的量。** 公差不限于 10，首项也任选。把 0.99 换成任意固定的 0 到 1 之间的数也行。这里控制的是一条数列上的误差总量，不能据此说每一项的平均误差更小，也不能把等差数列换成任意稀疏集合。

还有一个与整段有关的结论。[第 80 稿](../note-80/)把误差转移到两类半素数的组合上。每个半素数是两个素数的乘积，其中一个因子在四次方根或五次方根附近。第 81 稿把两类拆开：在原有精度下，整段哥德巴赫误差的平方和等于这两类各自的平方和相加。**想降低整段的指数，两类都要控制，不能靠它们相互抵消。**

## Exact scope

Theorem 1 uses the ordinary ordered von Mangoldt discrepancy $\mathcal E(n)=\sum_{m=1}^{n-1}\Lambda(m)\Lambda(n-m)-n\mathfrak S(n)$, with the singular series of §1. With [D], for every fixed $0<\eta<1$ there is $\delta(\eta)>0$ such that

$$\sum_{n\in\mathcal P}|\mathcal E(n)|^2\ll_\eta N^{19/8-\delta(\eta)}$$

uniformly for any **one** arithmetic progression in $(N,2N]$ of at most $N^{1-\eta}$ terms. This saves over the whole-range exponent, not over a density-scaled estimate. Consecutive short intervals are included.

For Theorem 2 let $A=D_{44}$ and $B=D_{55}$ be the weighted same-band discrepancies in (2), with the prime labels near $N^{1/4}$ or $N^{1/5}$ respectively. Both use a common reference $N$, not the individual target. For each fixed $0<\kappa\le 1/100$ and some $\delta(\kappa)>0$:

* The mixed-band discrepancy $D_{45}$ itself and $\mathcal E-A-B$, $D_{04}+A$, $D_{05}+B$ have squared sums $O_\kappa(N^{19/8-\delta})$ on the **whole** interval.
* The two same-band discrepancies have cross-sum $O_\kappa(N^{19/8-\delta})$ even after separate nonconstant integer affine changes of argument on a common interval staying in range.
* On any one progression in range, **without** a size restriction, the squared sum of $\mathcal E$ equals the sum of those of $A$ and $B$ up to $O_\kappa(N^{19/8-\delta})$. This includes the whole interval and the even targets.

No strict improvement of the whole-range $19/8$ upper exponent for $\mathcal E$, $A$ or $B$ is proved here. There is no all-target result, nonrepresentation record or solution of the signed B22 problem.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present Goldbach comparison.
* [Z] The frozen proof cites T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang as in [Hexagon 2612.01454v1](https://hexagonmath.org/pdf/2612.01454v1); their [updated author list](https://github.com/czynb666/goldbach-19-8/commit/af617a84fae60f3c40e6e54e99ffe2a9232678f4) includes Zihan Wang as fourth author. The ordinary $19/8$ bound, bilinear test, prime extraction, lifted graph and path inequalities are theirs. We use the estimates up to the endpoint identified in their §1.1, not a strict saving there.
* [P] [Note 80](../note-80/) supplies the two-band transfer, the single-wave critical levels and the major-arc comparison. It uses [Note 79r1](../note-79/) and [Note 64r1](../note-64/). Section 10 identifies the frozen source. Here the coarsening of dilated frequencies and the two distinct sizes of lifting primes give strict margins in (17)–(18) and (27). Immediately before (14), 'coarse center' refers to the dilated center $y_p(X)$, not the coarse observation $X$.
* Short-interval counts of integers **without** representations, surveyed in [Z] §1.2, are different from the squared discrepancies studied here, which also see represented integers.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_progressions.py
pdflatex -no-shell-escape -halt-on-error Progressions.tex
pdflatex -no-shell-escape -halt-on-error Progressions.tex
~~~

The standard-library script checks the primitive divisibility in (18), the residue lift in (22) and the exponent arithmetic of §§6–9 on finite grids. These tests do not establish the analytic estimates. The PDF may vary with the TeX distribution or build date.
