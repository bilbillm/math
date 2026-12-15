# 高峰有多宽 / The size of the high-frequency sets

[一页中文导读](FrequencyWidths-Guide-CN.pdf) · [English paper](FrequencyWidths.pdf) · [TeX](FrequencyWidths.tex) · [Frozen proof, revision 1](FrequencyWidths-76r1.md)

保留原始分离条件下的全部标签，对 $[N,2N]$ 的偶数得分做傅里叶变换。把频率区间的总长度定为 1，画一条高度为 $cN^t$ 的水平线。把越过这条线的所有频段长度加起来，这就是这篇稿子要算的量。它不是偶数个数。

其中 $S$ 两边都用冯·曼戈尔特权，$V$ 两边都用 Vaughan 权，$M$ 各用一种。三者都得到了高值区总长度的幂指数；$S$ 还得到了前面的常数。比如对 $S$，把水平线的高度翻倍，超过它的总长度之比趋近一半。

## Exact scope

For each row, $c>0$ and $t$ are fixed; **$3/2<t<$ the peak exponent of that row**. With $D_X(y)$ the measure where the absolute value of the even-target Fourier transform of (1) exceeds $y$:

* $S$: peak power $77/48$ and $D_S(cN^t)\sim (A/c)N^{35/48-t}$, with $0<A<\infty$ given by (7). All jump locations inside one limiting packet use just one internal phase in addition to the endpoint phase. The high-set absolute moments have equivalents for every fixed $p\ge0$, with an extra $\log N$ at $p=1$.
* $M$: peak power $1601/1024$ and $D_M(cN^t)=N^{705/1024-t+o(1)}$. The proof combines a quadratic tail estimate on each rational packet with signed tests whose centers move with the denominator. In revision 1 the jump claim explicitly restricts $P\le\kappa U_*/2$ so both $P$ and $2P$ fit (13).
* $V$: peak power $2339/1536$ and $D_V(cN^t)=N^{7/3-2t+o(1)}$. This follows by localizing Note 74. We give no leading constants for $M,V$.
* Equation (4) gives the powers of the moments of fixed complex linear combinations **above the indicated threshold**, excluding equality at a participating peak exponent. These frequency results do not improve the full second moment upper bound or give pointwise cancellation at every target. They do not prove the ordinary Goldbach conjecture.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 72](../note-72/) gives the rational comparison; [Note 73](../note-73/) the two-von-Mangoldt model and $p\ge2$ high-set equivalents; [Note 74](../note-74/) the signed bilateral packets; [Note 75](../note-75/) the mixed decomposition and jump argument. Exact source hashes are in §8.
* For the same weighted Möbius signal and its reciprocal-zeta transform see Akbary, Ng and Shahabi, [Corollary 1.6 and §4](https://arxiv.org/pdf/1306.1657#page=6). The local estimates do not require a negative moment of the zeta derivative at zeros. For different ordinary Goldbach Fourier and squared estimates see A. D. Droll, [Lemma 3.2](https://hexagonmath.org/pdf/2611.01394v1#page=11), and T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang, [Theorem 1.1](https://hexagonmath.org/pdf/2612.01454v1#page=1).

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_frequency_widths.py
pdflatex -no-shell-escape -halt-on-error FrequencyWidths.tex
pdflatex -no-shell-escape -halt-on-error FrequencyWidths.tex
~~~

The standard-library script tests formal divisor groupings, coprime jumps, the common phase grid and exponent margins, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
