# 两张频谱在四次处交叉 / A fourth-moment crossover

[一页中文导读](MixedCrossover-Guide-CN.pdf) · [English paper](MixedCrossover.pdf) · [TeX](MixedCrossover.tex) · [Frozen proof](MixedCrossover-75.md)

按原始分离条件保留全部标签，一边用冯·曼戈尔特权、另一边用 Vaughan 权，得到混合得分 $M$；两边都用 Vaughan 权，得到 $V$。对 $[N,2N]$ 内全部偶数的得分做傅里叶变换，混合频谱的最高峰更高，双 Vaughan 频谱则有更宽的高值区域。

把两个频谱按固定非零系数相加，再把绝对值的 $p$ 次方在频率上积分。令 $N$ 增大，当 $256/65\le p<4$，积分的增长幂指数由 $V$ 决定；当 $p>4$，则由 $M$ 决定。恰好四次时，两个指数都是 $1377/256$，没有抵消到更低的幂。这并不意味着两个积分的首项常数相等。

## Exact scope

For (1), the original, complete separated mixed transform has supremum $N^{\rho+o(1)}$ with $\rho=1601/1024$. Set $E_M(p)=p\rho-7/8$ and $E_V(p)=2339p/1536-1094/1536$.

* For each fixed $p\ge2$ and $0<\eta<65/1024$, the integral of $|\widehat M|^p$ over $|\widehat M|>N^{3/2+\eta}$ is $N^{E_M(p)+o(1)}$. For fixed $p\ge256/65$ this power holds for the entire integral.
* For each fixed $p\ge256/65$ and fixed nonzero complex $z,w$, the entire integral of $|z\widehat M+w\widehat V|^p$ has power $\max(E_M(p),E_V(p))$. The two powers meet at four. The high mixed values are isolated by taking two differences: prime versus semiprime denominators, then the two sides of an odd squarefree jump.
* This concerns **Fourier moments**, not powers of scores at individual targets. It does not give leading constants, determine the complete second moment, prove pointwise cancellation, or settle the ordinary Goldbach problem.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 72](../note-72/) gives the one-rational approximation, [Note 73](../note-73/) treats the two-von-Mangoldt case, and [Note 74](../note-74/) gives the bilateral Vaughan peaks. The squared upper input uses [Note 64r1](../note-64/) with [Note 70](../note-70/). See §6 for exact source hashes.
* For the same weighted Möbius signal and its reciprocal-zeta transform see Akbary, Ng and Shahabi, [Corollary 1.6 and §4](https://arxiv.org/pdf/1306.1657#page=6). Our local estimates (6)–(10) do not require a negative moment of the zeta derivative at zeros. For different ordinary Goldbach Fourier and squared estimates see A. D. Droll, [Lemma 3.2](https://hexagonmath.org/pdf/2611.01394v1#page=11), and T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang, [Theorem 1.1](https://hexagonmath.org/pdf/2612.01454v1#page=1).

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_mixed_crossover.py
pdflatex -no-shell-escape -halt-on-error MixedCrossover.tex
pdflatex -no-shell-escape -halt-on-error MixedCrossover.tex
~~~

The standard-library script tests the formal divisor grouping, parity and gcd factors, odd jumps and moment power balances, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
