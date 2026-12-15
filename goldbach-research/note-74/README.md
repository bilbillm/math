# 两组波动能互相抵消吗？ / Separated Fourier peaks for the two B22 residuals

[一页中文导读](VaughanPeaks-Guide-CN.pdf) · [English paper](VaughanPeaks.pdf) · [TeX](VaughanPeaks.tex) · [Frozen proof](VaughanPeaks-74.md)

对每个偶数，先把原分离条件下全部标签和全部公因数组的带符号得分加起来。两边都用冯·曼戈尔特权的结果记作 $S$，两边都用 Vaughan 权的记作 $V$，一边用一种的记作 $M$。

[第 73 稿](../note-73/)找到了 $S$ 的一批傅里叶峰。这次在**另一批频率**上看到了 $V$ 的峰。两批峰分得开：当一方在自己的峰上特别大时，另外两种得分的傅里叶和都明显小。因此，即使把 $V-M$ 和 $S-M$ 按不同比例组合，也不能把整体波动消掉。

对 $[N,2N]$ 的偶数先逐个计算、再平方求和：

| 逐个计算的量 | 平方和下界指数 | 平方和上界指数 |
|:--|--:|--:|
| 原始 $V$ 或原始 $S$ | $7/3$ | $19/8$ |
| $z(V-M)+w(S-M)$，两系数的模平方和为 1 | $7/3$ | $7/3$ |

下界保留正的常数倍。上界列只列幂指数，允许任意小的正数损失。**上下界指数相同的是差值的组合，不是原始双余项。** 对于实系数的上述组合，两种符号各自在至少 $N^{1-\epsilon}$ 个偶数上达到 $N^{2/3-\epsilon}$ 的绝对值。这不代表各占固定比例，也不代表每个偶数都有同样的行为。

## Exact scope

* Theorem 1 proves (2) with and without subtracting the common mixed choice. The two eigenvalues of the unnormalized Gram matrix of $V-M,S-M$ both have power $7/3$. For the sign counts, the coefficients are real, the common mixed choice is subtracted, and each fixed $\epsilon>0$ is allowed for all sufficiently large $N$.
* Theorem 2 proves the sharp power $\rho=2339/1536$ for the maximum of the even-target Fourier transform of $V$. For each fixed $0<\eta<35/1536$ and $p\ge2$, the integral of $|\widehat V|^p$ above the threshold $N^{3/2+\eta}$ has power $p\rho-1+2(221/1536)$. At $p=2$ this part alone is at least $c_\eta N^{7/3}$.
* For $p\ge134/35$ the **whole Fourier integral** has that power, including $1377/256$ at $p=4$. No leading constants are asserted. These are not individual target fourth moments.
* The factors chosen in §§2–6 describe **frequency denominators**, not restrictions on short labels. There is no extra clipping, gcd selection or marking. The pointwise residual estimate and the ordinary binary Goldbach problem remain open here.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 72](../note-72/) supplies the rational-term comparison and upper powers. [Note 73](../note-73/) treats $S$, not the new peaks of $V$ or $V-M$. [Note 70](../note-70/) supplies the corrected second-moment comparisons, [Note 64r1](../note-64/) the raw squared upper bound. [Note 71](../note-71/) studies selected subfamilies. See §8 for frozen hashes.
* For different ordinary Goldbach Fourier and squared estimates see A. D. Droll, [Lemma 3.2](https://hexagonmath.org/pdf/2611.01394v1#page=11), and T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang, [Theorem 1.1](https://hexagonmath.org/pdf/2612.01454v1#page=1).

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_vaughan_peaks.py
pdflatex -no-shell-escape -halt-on-error VaughanPeaks.tex
pdflatex -no-shell-escape -halt-on-error VaughanPeaks.tex
~~~

The standard-library script tests divisor groupings, the prime-power gcd split, strip counts and exponent balances, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
