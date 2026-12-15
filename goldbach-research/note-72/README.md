# 让不同目标互相抵消 / Fourier sums of the signed B22 residuals

[一页中文导读](FourierResidual-Guide-CN.pdf) · [English paper](FourierResidual.pdf) · [TeX](FourierResidual.tex) · [Frozen proof](FourierResidual-72.md)

对每个目标数，按原来的分离条件把所有标签加起来，得到一个带正负号的得分。再让不同目标的得分按同一种节奏旋转后相加。第 72 稿证明：在任意一个频率，只需要单独计算**至多一个小分母分数**带来的主项，其余误差的上界指数为 $3/2$。

不扣除这一主项时，整批有符号和有以下上界。指数都允许加任意小的正数。

| 原始长权重 | 两侧冯·曼戈尔特 | 单侧 Vaughan | 两侧 Vaughan |
|:--|--:|--:|--:|
| 上界指数 | $77/48$ | $1601/1024$ | $2339/1536$ |

这些指数允许所有公因数组同时参与，但不包括再按标记、振幅或素数区间筛过的标签。它们反映的是**不同目标之间**的抵消，不能用来断言每个偶数单独的得分都小。

## Exact scope

* Theorem 1 holds on every interval $I\subset[N,2N]$ and at every frequency for the complete original separated short weights (2). The global bounds (3) also hold after restriction to the evens or any **single** arithmetic progression, by averaging shifted frequencies.
* The upper power improves to $3/2$ away from the windows $\|\xi-t/q\|\le 1/(qN^{5/6})$, with $q\le N^{1/6}$. Under parity restriction check both $\xi$ and $\xi+1/2$; for a single progression check all corresponding translates.
* Theorem 2 gives the one-term comparison (5)–(6). Its more general version requires **both** the stated record tests and the supremum-plus-variation bound $O_\epsilon(N^\epsilon)$ in the target variable for each label pair. The stronger powers in (3) are not asserted for these general tests.
* There is no bound of the displayed strength here for the sum of absolute values over targets, no improved squared-sum claim, and no conclusion on the ordinary Goldbach exception count.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Notes 69](../note-69/) and [70](../note-70/) supply the arithmetic and corrected comparisons; see also [Note 64r1](../note-64/) and [Note 68](../note-68/). Frozen hashes are in §7.
* A. D. Droll, [Lemma 3.2(2)](https://hexagonmath.org/pdf/2611.01394v1#page=11), already gives the centered $X^{3/4}\log^3 X$ Fourier bound in the ordinary one-label model. Here (9) sums absolute values across short labels; the resulting transform is in the target variable with moving cutoffs. [Note 71](../note-71/) used selected prime bands for first moments, not the complete weights in (3).

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_fourier_residual.py
pdflatex -no-shell-escape -halt-on-error FourierResidual.tex
pdflatex -no-shell-escape -halt-on-error FourierResidual.tex
~~~

The standard-library script tests divisor regrouping, formal tail algebra using (21), rational spacing and exponents, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
