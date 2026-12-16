# 长等差数列的哥德巴赫误差 / Long progressions in binary Goldbach

[一页中文导读](LongProgressions-Guide-CN.pdf) · [English paper](LongProgressions.pdf) · [TeX](LongProgressions.tex) · [Frozen proof](LongProgressions-84.md)

从 $N$ 到 $2N$ 中按固定步长选出 $L$ 项，考察这些目标数上普通哥德巴赫加权计数误差的平方和。上界的基准指数是 $19/8=2.375$。如果选到 $N^{0.98}$ 项，第 81 稿已证明能压低指数，这次能明确降到 $2.37375$。同一估计也适用于第 82 稿的任意短权。所有上界都允许任意小的正指数损失。

项数超过 $N^{33/35}$ 时，新公式比第 83 稿中对应的短权公式更好。项数达到 $N$ 时，新增节省为零。这里没有证明最优指数、全区间改进或逐点结论，也不能任选同样多个整数来代替等差数列。第 83 稿对原始 B22 带符号余项给出的估计仍然更强。

## Exact scope

Using [D], Theorem 1 gives the bound

$$N^{7/3}+\min\{N^{19/10}\sqrt L,\ N^{37/16}L^{1/16}\}$$

up to subpower factors for the total squared error of the ordered von Mangoldt convolution on any one arithmetic progression in $[N,2N]$. For $L\le N^{1-\eta}$ and $0<\eta\le 2/35$, this gives the explicit saving $\eta/16$ in the exponent before the arbitrarily small loss. It is not the whole-range bound multiplied by the density of the progression. For a subset one can use the length of a containing progression.

Equation (2) includes both signs, prime-only log weights or von Mangoldt weights, and disjoint products of physical intervals with auxiliary boxes. The two label lists use fixed coefficients across targets up to the activity and complexity rules in §1. The contribution depending on $L^{1/16}$ is new here relative to the earlier notes; the square-root term comes from Note 83. The input is an estimate on the fourth moment after grouping frequencies by multiples of the progression step. Section 8 shows the two losses in the final count.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present Goldbach comparison.
* [Z] The frozen proof cites T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang as in [Hexagon 2612.01454v1](https://hexagonmath.org/pdf/2612.01454v1); their [updated author list](https://github.com/czynb666/goldbach-19-8/commit/af617a84fae60f3c40e6e54e99ffe2a9232678f4) includes Zihan Wang as fourth author. The ordinary whole-range $19/8$ estimate, underlying bilinear lattice method, label exchange, graph lifts and path counts are theirs.
* [A] [Note 81](../note-81/) gives a qualitative power saving on progressions of at most $N^{1-\eta}$ targets for fixed $\eta>0$ in the ordinary problem. [W] [Note 82r1](../note-82/) handles arbitrary short weights on the whole range. [T] [Note 83](../note-83/) gives the integer folding method and the stronger range for the original B22 integrals. Here the selection handles incompletely occupied cells and changes in the levels and factor lengths. See §9 for the exact inputs and pins.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_long_progressions.py
pdflatex -no-shell-escape -halt-on-error LongProgressions.tex
pdflatex -no-shell-escape -halt-on-error LongProgressions.tex
~~~

The standard-library script checks graph exponents, closed-boundary equalities, the incomplete occupancy calculation and CRT lifts on finite grids. It does not establish the analytic estimates. PDF files may vary with TeX distribution or build date.
