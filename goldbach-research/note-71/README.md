# 两组偏差方向相反 / Opposite biases on the same B22 lists

[一页中文导读](UnitBias-Guide-CN.pdf) · [English paper](UnitBias.pdf) · [TeX](UnitBias.tex) · [Frozen proof](UnitBias-71.md)

挑四段互不相交的素数区间，每两个区间各取一个素数相乘，得到短标签 $a,b$。它们满足原分离条件，未标记，实际振幅都是 1。对每个偶数 $n$，把标签分成两组：$a,b$ 都与 $n$ 互质的，和其余的。

在 $[N,2N]$ 的偶数上把带正负号的得分相加，提取公式 (3) 共同的正比例因子，得到以下**首矩主项系数**：

| 两侧的长权重 | 都与目标互质 | 其余 | 两组合计 |
|:--|--:|--:|--:|
| 双冯·曼戈尔特权 | +33 | −30 | +3 |
| 单侧 Vaughan 权 | +21 | −21 | 0 |
| 双 Vaughan 权 | +12 | −12 | 0 |

这说明把两组分开、先各自取绝对值，会失去此处真正存在的主项抵消。**零表示这一阶的系数为零**，不是总分为零，也不表示每个偶数都能抵消。表格只针对同一批特选标签，不是整个 B22 的结论。

## Exact scope

The bands in §1 have log width $X$, where $L^{3/50}\le X\le(\log N)/200$ and $L=1+\log N$. Unit means the single triple $(1,1,1)$; because the two labels are coprime, off is all other triples on these lists. The first moment in (3) has error $O(N^{5/3}e^{-X})$ over the full stated range, and its common positive factor is of order $N^{5/3}X^4/L^6$.

* The squared sum on even targets is bounded below by a constant times $N^{7/3}X^8/L^{12}$ for every entry with nonzero coefficient, and for each nonzero difference between an entry and the first row in the same column. This follows from (3) and Cauchy.
* The matching upper **power** $O_\epsilon(N^{7/3+\epsilon})$ holds on the off column and on those differences throughout the range. For the unit column and the all-class double-von-Mangoldt sum, the matching upper bound here requires $X=o(\log N)$. The sign-count assertion (5) is stated in the corresponding matching regimes only.
* Two zero entries refer to the signed **first moment** after the classes are recombined, not the second moment and not an individual target. No optimal logarithms, cancellation for the full residual, or ordinary Goldbach exception count are asserted.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 69](../note-69/) and [Note 70](../note-70/) give the corrected arithmetic comparisons. The proof of (7) subdivides each prime band into narrow multiplicative intervals and uses common, class-dependent occupancy functions and label boxes; no arbitrary label-dependent version of the second comparison is needed.
* [Note 67](../note-67/) already exhibits off-diagonal signed biases for double von Mangoldt weights. This note evaluates the unit class and its complement on the same lists, for all four long-weight choices. [Note 64r1](../note-64/) gives the Chebyshev input and [Note 66](../note-66/) the squared upper bounds. Frozen source hashes are in §6.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_unit_bias.py
pdflatex -no-shell-escape -halt-on-error UnitBias.tex
pdflatex -no-shell-escape -halt-on-error UnitBias.tex
~~~

The standard-library script tests exact even-period averages, local Euler products and the leading subset counts, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
