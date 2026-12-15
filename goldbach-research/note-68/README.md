# 扣除删弧端点偏差后的误差 / Square-root error on average after endpoint correction

[一页中文导读](CorrectedArcs-Guide-CN.pdf) · [English paper](CorrectedArcs.pdf) · [TeX](CorrectedArcs.tex) · [Frozen proof](CorrectedArcs-68.md)

第 67 稿找到两组带符号的例子：原题对不同分母删去的小弧宽度不同，留下了可以累积的偏差。这一稿用目标数、两个短因子和实际弧宽写出修正项 $B$，不需要再数任何长素数。因为原来的量 $T$ 把那部分减掉了，所以修正后是 $T+B$。

**在三个最大公因数 $(a,b),(a,n),(b,n)$ 不全相等的各组，修正后的误差平方和上界从 $N^{7/3+\epsilon}$ 降到 $N^{2+\epsilon}$。** 从 $N$ 到 $2N$，除以目标数的个数再开平方，就是均方根至多为 $N^{1/2+\epsilon}$ 量级。这里 $\epsilon$ 是任意固定正数。第 67 稿两个例子一正一负的总偏差，都能由 $-B$ 解释到更小的误差范围。

只估计两边都用冯·曼戈尔特权的分支。这里没有证明每个目标数的误差都是平方根大小，也没有处理 $(1,1,1)$ 等三个公因数都相等的核心类。新上界是否最优，仍未确定。

## Exact scope

Theorem 1 gives $\mathcal V(T+B)\ll_\epsilon N^{2+\epsilon}$ for the off-diagonal triples, with the original moving arc radii, sharp prefixes and zero offset. It uses the von Mangoldt weight on **both** sides. The norm permits absolute summation over the classes and quadratic variation over disjoint boxes with the fixed-complexity record lists of Note 66. It does not take absolute values between all individual label pairs.

For each example in Note 67, the signed first moment of $T$ is that of $-B$ up to $O_\epsilon(N^{3/2+\epsilon})$ by Cauchy–Schwarz. This does not change the obstruction at exponent $7/3$ for the **uncorrected** statistic. The corrected bound is neither a pointwise estimate of exponent $1/2$ nor a bound for the other Vaughan weight, the entire B22 sum or the ordinary binary Goldbach error.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 64r1](../note-64/) supplies the local character estimates, [Note 65](../note-65/) the Fourier estimate for disjoint boxes, and [Note 66](../note-66/) the class definitions and earlier upper bound. [Note 67](../note-67/) identifies the signed endpoint bias on two explicit sublists. Section 7 gives the exact source hashes.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_corrected_arcs.py
pdflatex -no-shell-escape -halt-on-error CorrectedArcs.tex
pdflatex -no-shell-escape -halt-on-error CorrectedArcs.tex
~~~

The standard-library script tests finite arithmetic identities for the translations and multipliers, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
