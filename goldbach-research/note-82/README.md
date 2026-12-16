# 哥德巴赫误差中小因子的三个范围 / Arbitrary short weights in binary Goldbach

[一页中文导读](ShortWeight-Guide-CN.pdf) · [English paper](ShortWeight.pdf) · [TeX](ShortWeight.tex) · [Frozen proof, revision 1](ShortWeight-82r1.md)

把 100 写成 $3\times13+1\times61$，也可以写成 $2\times19+2\times31$。给小因子 1、2、3 一张打分表。如果给 2 打零分，这两种拆法就只剩第一种。正式计数时，每边各有一张表，素数还要乘上对数权重。对从 $N$ 到 $2N$ 的每个目标数，用实际得分减去相应的理论预测，最后把偏差平方相加。

第 82 稿允许小因子取到立方根量级。**要逼近原来的平方和上界，只有三段大小还可能起作用：特别小的数、靠近五次方根的数、靠近四次方根的数。** 只要任意一边同时避开这三段，平方和上界的指数就从 $19/8$ 降低一个固定的量。三段的宽度按幂次计算，可以先取得任意窄。这里没有证明每段都会达到原上界。普通哥德巴赫问题的小因子为 1，仍在未排除的范围里。

## Exact scope

For either sign, weight $ak\pm b\ell=n$ by $u_a v_b\Lambda(k)\Lambda(\ell)$, with integer labels $1\le a,b\le(4N)^{1/3}$ and bounded complex coefficients fixed across the targets. Either long factor may be restricted to primes with logarithmic weights. Theorem 1 uses the explicit gcd-sensitive prediction (1)–(2) and bounds the **sum of squared discrepancies** by $O_\epsilon(N^{19/8+\epsilon})$, using [D]. If either coefficient list is supported outside

$$[1,N^\eta]\cup[N^{1/5-\eta},N^{1/5+\eta}]\cup[N^{1/4-\eta},N^{1/4+\eta}],$$

the bound is $O_\eta(N^{19/8-\delta(\eta)})$ with $\delta(\eta)>0$ for any fixed $\eta>0$. This is a saving for the terms outside the bands, not a claim of a matching lower bound within them.

The theorem allows disjoint physical intervals, or disjoint products of physical intervals and boxes in a fixed number of additional coordinates. The latter are sums of one coordinate per side; distinct values have polynomial separation in a logarithmic range. There may be polynomially many records, subject to the total absolute weight per label and the single activity interval per record in §1. The boxes may vary with the target. The coefficients are **not** unrestricted target-by-target choices. Theorem 2 gives the possible label scales at the threshold for the corresponding Fourier fourth moment.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present Goldbach comparison.
* [Z] The frozen proof cites T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang as in [Hexagon 2612.01454v1](https://hexagonmath.org/pdf/2612.01454v1); their [updated author list](https://github.com/czynb666/goldbach-19-8/commit/af617a84fae60f3c40e6e54e99ffe2a9232678f4) includes Zihan Wang as fourth author. The ordinary $19/8$ bound, bilinear test, prime extraction, lifted graph and path inequalities are theirs. We use the estimates up to the endpoint identified in their §1.1, not a strict saving there.
* [S] [Note 64r1](../note-64/) gives the character bounds and the active-record box transfer. Its scale-sensitive estimate already supplies the fourth moment from the fourth root upward. [C] [Note 79r1](../note-79/) treats special short coefficients and consecutive **prime** dilations. [P] [Note 80](../note-80/) treats a specified positive semiprime weight. In this note we treat an arbitrary unexpanded atom and combine prime and **integer** dilations. Section 10 gives the pins.
* [Droll, Hexagon 2611.01394v1](https://hexagonmath.org/pdf/2611.01394v1) uses Ramanujan centering at label one. [Note 69](../note-69/) and [Note 80](../note-80/) already give the two-label local factors. Sections 8–9 give the finite physical transfer with the two sides, signs and cuts used here.
* This does not lower the ordinary whole-interval exponent, establish an all-target bound or complete the signed B22 problem.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_short_weight.py
pdflatex -no-shell-escape -halt-on-error ShortWeight.tex
pdflatex -no-shell-escape -halt-on-error ShortWeight.tex
~~~

The standard-library script checks the graph exponents, the revised hybrid mean calculation in §5, the integer CRT lift and the local Euler factors on finite grids. These tests do not establish the analytic estimates. The PDF may vary with the TeX distribution or build date.
