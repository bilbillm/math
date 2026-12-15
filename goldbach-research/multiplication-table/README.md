# 乘法表里，一个答案透露多少信息？ / Multiplicity in integer products

从一张 6 × 6 的乘法表**随机选一格**。如果只告诉你答案是 12，原来那格可能是
2 × 6、3 × 4、4 × 3、6 × 2，共四种。我们问的是：表很大时，通常会有多少格给出同一答案？先抽格子而不是先抽答案，出现很多次的数字也更容易被抽到。

这是由哥德巴赫研究中的约数窗口引出的**独立数论问题**。本目录不计作逐点 B22 的已证进展，不涉及工作台提交或积分。

## 第 54 稿 · 确定性乘法表

[一页中文导读](Multiplicity-Guide-CN.pdf) · [English paper](Multiplicity.pdf) · [TeX](Multiplicity.tex) · [审查底稿](Multiplicity-54.md)

- 从固定 $k$ 个区间中分别取出一个整数，区间上界的对数同量级。设 $L$ 是这些对数的最大值，$M(m)$ 是积 $m$ 的有序表示数，$\Omega(m)$ 是算重数的质因子个数。
- $\log M(m)$ 和 $\max\{0,(\log k)\Omega(m)-(k-1)\log L\}$ 的差具有一致的指数尾界。因此在普通乘法表，平均损失的信息是 $(k\log k-k+1)\log L+O(1)$，单位为自然对数。这里的有界余项不等于已经求出了常数项。
- 若逐步筛掉含小质因子的数，乘积开始足以恢复各因子（不计位置互换）。第 54 稿给出这个过渡带内的正态分布公式和不同积的首项。公式是按总格数计的加性近似，不能借此推出普通乘法表不同答案数的首项常数。

### What the comparison is with

The sharp point here is a uniform exponential error tail (hence a bounded error for average information loss), for every fixed dimension, through a moving roughness cutoff. The proof switches weights at the largest scale carrying a graph cycle. The sampling is by **ordered tuple**, not by distinct integer.

- [Pippenger](https://arxiv.org/abs/math/0408043) gave the order of the two-factor information loss. [Mastrostefano, §§4.2, 5, in particular (5.8)–(5.11)](https://arxiv.org/html/2005.04663v2) explicitly anticipated the coefficient $\log 4-1$ and gave a weighted collision bound in the ordinary square table. Together with the elementary lower direction of (12), that bound already yields the leading coefficient and the ordinary normal limit, with a weaker entropy remainder. We do **not** claim those two conclusions or his sharp random two-slot threshold as new.
- [Afifurrahman–Corrigan](https://arxiv.org/abs/2501.15372) study positive integer moments of restricted divisor functions. The classical distinct-product orders are due to [Ford](https://doi.org/10.4007/annals.2008.168.367) and [Koukoulopoulos](https://arxiv.org/abs/0809.1072). [Ford–Gabdullin–Pratt](https://arxiv.org/abs/2611.15534) count integers with many divisors in a dyadic window.
- [Ford, Theorem 1 and Corollary 2](https://arxiv.org/abs/1901.02548) already locate the two-dimensional rough transition. [Schlitt](https://arxiv.org/abs/2603.19212) has uniform estimates in a quantitatively controlled class of prime sets; a growing excluded initial segment does not keep the same positive density with a common error constant. [Pouly](https://hexagonmath.org/pdf/2611.01202v1) and [Pouly](https://hexagonmath.org/pdf/2611.01196v1) treat related harmonic-layer and additive-displacement experiments.

## Scope and verification

AI-assisted mathematical research drafts. Each listed proof draft was checked in two separate AI mathematical reviews, not by a human journal referee or by Lean. No blanket priority claim. This is an adjacent result in multiplicative number theory, not a pointwise B22 result, workbench submission or points award.

The SHA-256 of the reviewed Note 54 source is `d2e9810dcdb0b95eed8288b398e29880cb876c8a60034bdee4a4eaaf21e3380e`. The typeset release adds the literature distinctions above and uses the slack upper endpoint $8L$ rather than $4L$ in §§3–4: when a row has logarithm up to $2L$, the integer bin can be $1+\lfloor2L\rfloor$ before dyadic rounding. Actual table rows have logarithm at most $L$. This changes no conclusion. Read the PDF or TeX for the corrected wording.

From this directory, with Python 3.9+ and standard TeX Live for the optional rebuild:

```sh
sha256sum -c SHA256SUMS
python3 check_tables.py
pdflatex -no-shell-escape -halt-on-error Multiplicity.tex
```

The Python checks verify the reviewed source hash and finite rank, cycle, component and counting identities. They do not prove the analytic bounds or limits. A locally regenerated PDF may have different metadata; check the distributed hashes before rebuilding.
