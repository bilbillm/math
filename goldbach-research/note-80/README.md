# 哥德巴赫计数与两种半素数计数 / A positive semiprime comparison for the ordinary Goldbach error

[一页中文导读](PositiveTransfer-Guide-CN.pdf) · [English paper](PositiveTransfer.pdf) · [TeX](PositiveTransfer.tex) · [Frozen proof](PositiveTransfer-80.md)

同一个整数，可以写成两个素数之和、一个素数与一个半素数之和，或两个半素数之和。半素数是两个素数的乘积。对每种写法，按公式 (1) 的规则计分，减去它自己的预测值。依次把这三种偏差记成甲、乙、丙。

**甲与丙之差、甲与乙之和，分别平方再求和，指数都能比 $19/8$ 降低一个固定的量。** 所以要突破原来 $19/8$ 的平方和上界，三题中解出任意一道就够了。这里降低的是两项比较误差的指数，普通哥德巴赫计数本身还没突破。

并非所有半素数都计入。每个乘积要有一个指定的素数因子，落在 $N$ 的四次方根或五次方根附近的窄带。两带的系数分别取 $3/4$ 和 $4/5$，再乘整个乘积的对数。这样选系数，正好让证明里两类难处理的项相消。

## Exact scope

Fix $0<\kappa\le 1/100$. The distinguished prime $a$ in each ordered product $ap$ lies in $[N^{1/r-\kappa},N^{1/r+\kappa}]$ with $r=4$ or $5$. Its weight is $(r-1)\log(ap)/r$. Allow all ordered choices and coincidences. For the predicted values the local factors and integrals in (1)–(2) matter. With [D], some $\delta(\kappa)>0$ satisfies

$$\sum_{N<n\le 2N}\left(|{\cal E}(n)-D_{11}(n)|^2+|{\cal E}(n)+D_{01}(n)|^2\right)\ll_\kappa N^{19/8-\delta(\kappa)}.$$

Here $\mathcal E$ is the ordinary von Mangoldt discrepancy, including prime powers. One may replace it by $D_{00}$ for genuine primes. The equivalence concerns **existence** of a fixed power saving for an individual squared sum, allowing different savings. It holds on all targets or on the even targets. It does not yield pointwise cancellation, an improved exceptional-set estimate, or a proof of Goldbach. The products here use two bands on the common scale $N$ with no separation test. This is not the four-prime discrepancy of [Note 79r1](../note-79/).

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present Goldbach comparison.
* [Z] The frozen proof cites T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang as in [Hexagon 2612.01454v1](https://hexagonmath.org/pdf/2612.01454v1); their [updated author list](https://github.com/czynb666/goldbach-19-8/commit/af617a84fae60f3c40e6e54e99ffe2a9232678f4) includes Zihan Wang as fourth author. The ordinary $19/8$ bound, bilinear test, prime extraction, lifted graph and path inequalities are theirs. We use the estimates up to the endpoint identified in their §1.1, not a strict saving there.
* [Note 79r1](../note-79/) supplies the joint collision argument for two successive prime dilations. [Note 64r1](../note-64/) supplies the local estimates. Section 10 gives the frozen hashes. The cancellation in §3 combines three expansions of Heath-Brown's generalized Vaughan identity.
* [Alpha Squared Labs](https://github.com/alpha-squared-labs/Lean-Goldbach/tree/a6bda044bbd8c179aca1031c19e93a379beed934) already use signed comparisons and truncated convolution logarithms in an exceptional-set problem with a different reference and correction. See also [Z], §1.2.
* Related but distinct questions are studied by N. Evans in [Correlations of almost primes](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/correlations-of-almost-primes/08F8E4E4C36F68ED6DDA373CCAF7A221) and by Y. Li in [Cofactor projections](https://hexagonmath.org/2612.02050v1).

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_positive_transfer.py
pdflatex -no-shell-escape -halt-on-error PositiveTransfer.tex
pdflatex -no-shell-escape -halt-on-error PositiveTransfer.tex
~~~

The standard-library script checks formal log coordinates in the convolution identity, the signed cancellations, local prime factors and affine margins on finite inputs. These tests do not establish the analytic estimates. The PDF may vary with the TeX distribution or build date.
