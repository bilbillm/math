# 所有标签加完后，波动仍在 / Large Fourier values of the complete separated sum

[一页中文导读](PeakSpectrum-Guide-CN.pdf) · [English paper](PeakSpectrum.pdf) · [TeX](PeakSpectrum.tex) · [Frozen proof](PeakSpectrum-73.md)

**先加，再平方。** 对每个偶数，先把原分离条件下全部标签和全部公因数组的带符号得分加在一起，允许它们互相抵消。把结果平方，再对 $[N,2N]$ 的全部偶数求和。对于两边都用冯·曼戈尔特权的原积分，这个平方和至少有 $N^{7/3}$ 量级。

过去从特选标签上得到的下界，不能说明其余部分加回来之后还剩多少。这次不再挑选标签。证明找出一整批产生峰值的频率，算出了这些峰对平方和的首项贡献。原平方和已有的上界指数是 $19/8$，与下界指数仍相差 $1/24$。

## Exact scope

Use the even-target transform $\mathcal S_N$ of (1). All original separated pairs are included with the exact short Möbius weights and both long weights are von Mangoldt. This is **not** a result for the bilateral Vaughan choice.

* For each fixed $p\ge2$ and $0<\eta<5/48$, the integral of $|\mathcal S_N|^p$ over $|\mathcal S_N|>N^{3/2+\eta}$ is asymptotic to $C_p N^{77p/48-7/8}$, with $0<C_p<\infty$ given in (6).
* For fixed $p>12/5$, the **whole** Fourier integral has that equivalent. The endpoint $12/5$ is not addressed. In particular, $p=4$ measures a sum over four even targets with $n_1+n_2=n_3+n_4$, not fourth powers of individual scores.
* At $p=2$ the full sum of squares has a **lower bound only** from this argument, with normalized liminf at least $C_2$. The Fourier supremum has sharp power $77/48$, up to an arbitrarily small upper power loss. No pointwise cancellation theorem or lower bound for the number of ordinary Goldbach exceptions follows.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 72](../note-72/) gives the one-rational comparison, and [Note 64r1](../note-64/) gives the input squared upper bound. [Note 67](../note-67/) and [Note 71](../note-71/) concern selected subfamilies. Note 45 already uses the parity-paired short Möbius sums for a different, raw physical quantity. Here subtracting the arcs changes both the multiplier and the relative weight of the shifted term. See §7 for exact source hashes.
* For different ordinary Goldbach Fourier and squared estimates see A. D. Droll, [Lemma 3.2](https://hexagonmath.org/pdf/2611.01394v1#page=11), and T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang, [Theorem 1.1](https://hexagonmath.org/pdf/2612.01454v1#page=1). Here the frequency is dual to the targets of an already arc-restricted, weighted integral.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_peak_spectrum.py
pdflatex -no-shell-escape -halt-on-error PeakSpectrum.tex
pdflatex -no-shell-escape -halt-on-error PeakSpectrum.tex
~~~

The standard-library script tests complete periods, parity coefficients, local density factors and moment power balances, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
