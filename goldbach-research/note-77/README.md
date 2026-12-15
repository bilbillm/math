# 双 Vaughan 权高峰的对数指数 / Logarithmic energy of the bilateral Vaughan peaks

[一页中文导读](LogEnergy-Guide-CN.pdf) · [English paper](LogEnergy.pdf) · [TeX](LogEnergy.tex) · [Frozen proof](LogEnergy-77.md)

同样是 $N^{7/3}$ 的主幂，把高峰的能量除以它，两条曲线表现很不一样。双冯·曼戈尔特权 $S$ 留下一个有限的正数，双 Vaughan 权 $V$ 却还要乘上一个指数趋向 28 的对数因子。这个差别出现在把所有标签按原分离条件合起来之后，不是从一小批挑出来的标签上算的。

这里的能量指傅里叶变换绝对值的平方积分。只在超过给定高度的位置上积分，本稿能同时给出匹配的对数上、下界。连其余频率一起计入时，对 $V$ 的完整偶数目标平方和这里只得到下界。

## Exact scope

Let $L=1+\log N$, $c>0$ and $0<\eta<35/1536$ be fixed. On even targets in $[N,2N]$, use the complete separated sequences (1) without extra label filters. For $Z=a_1V+a_2S+a_3M$ with fixed complex coefficients and $a_1\ne0$, the integral of $|\widehat Z|^2$ over $|\widehat Z|>cN^{3/2+\eta}$ is

$$N^{7/3}(\log N)^{28+o(1)}.$$

The two bounds differ by at most powers of $1+\log L$. No leading constant is given. The lower bound transfers by Parseval to the full unnormalized sum of $|Z(n)|^2$. The power of the full sum for $V$ alone remains undetermined here. There is no pointwise conclusion, proof of B22 or proof of ordinary Goldbach.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 72](../note-72/) supplies the rational comparison. [Note 73](../note-73/) already gives the high-set equivalent for $S$, [Note 74](../note-74/) the power for $V$, [Note 75](../note-75/) the mixed bound and [Note 76r1](../note-76/) widths in the three branches. See §8 for hashes.
* Granville, Koukoulopoulos and Maynard study [moments of partially smoothed Möbius divisor sums](https://arxiv.org/abs/1606.06781). Lartaux studies a [two-divisor Hooley function with character weights](https://arxiv.org/abs/2102.06252). Related preprints include W. Aquila’s [one-divisor absolute moments](https://hexagonmath.org/2611.01098v1) and B. Pouly’s [local Vaughan cells with prescribed divisors](https://hexagonmath.org/2611.01195v1). Here both negative local assignments are Möbius assignments, with the moving strip from (1) removed.
* For the distinct ordinary Goldbach mean-square problem see T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang, [Theorem 1.1](https://hexagonmath.org/pdf/2612.01454v1#page=1).

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_log_energy.py
pdflatex -no-shell-escape -halt-on-error LogEnergy.tex
pdflatex -no-shell-escape -halt-on-error LogEnergy.tex
~~~

The standard-library script tests divisor groupings, signed four-slot coefficients, the Laurent identity (21), marked prime assignments and exponent arithmetic, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
