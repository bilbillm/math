# 正负两边都很大，差能有多小？ / Opposite signs at the B22 endpoint

[中文一页导读](OppositeSigns-Guide-CN.pdf) · [English paper](OppositeSigns.pdf) · [TeX](OppositeSigns.tex) · [审查底稿](OppositeSigns-55.md)

第 50 稿留下了一个问题：把负项一律改为正项，估计就一定不够吗？第 55 稿在一类确切的例子中给出答案。这里只数原 B22 分离条件下的加权方程 $ap+bl=n$（$p,l$ 为素数），不是数 $p+l=n$ 的拆法。

令 $L=\log n$。取固定无平方因子整数 $g>1$，只考虑 $g$ 整除的偶数 $n$。只要求 $a,b$ 各自不超过 $\exp(W)$ 的不同素因子之积都恰好是 $g$；这些素因子的次数可不同。比如 $g=2$ 时，两边都必须是偶数，且不能含这个范围里的奇素因子。

- **几乎所有目标。** 在 $W=\sqrt L$ 处，正账和负账分别渐近于同一个显式正数乘 $n\mathfrak S(n)$；两者的差却比 $n$ 小得多。第 50 稿原先只给到了指数尺度的下界。在这里，直接丢掉符号已经不可能证明 $o(n)$。
- **最坏目标。** 把 $W$ 提高到 $W_*=\sqrt L(\log L)^{1/4}$，仍有一列目标的两笔账都与 $n$ 同量级。只有再看 $W/W_*\to\infty$ 时的结论，才能从本稿的绝对上界直接推出这一类对每个目标都是 $o(n)$。所有结论都在式 (1) 规定的范围内。
- **没有推出的结论。** 两笔账分别的首项属于有真实素数对的方程；原深弧积分只转移带符号的估计。没有证明 $W=\sqrt L$ 时每个目标的抵消，没有覆盖全部未标记短因子，也没有证明完整的 B22 或强哥德巴赫。

## Result and inputs

In this fixed profile the two nonnegative sign masses have the same additive main term (5), outside a common exceptional set of stretched-exponentially small relative size, uniformly in the allowed moving cutoff. The Gaussian factor $\Phi(\Delta)^2$ is a different transition from the worst-target threshold (6). The main term is not asserted to be a relative equivalent when that Gaussian factor tends to zero.

The restricted-divisor collision estimate of [Note 54](../multiplication-table/Multiplicity.pdf) selects the incidences that carry absolute mass. The other inputs are the square estimate in [Note 49](../notes-42-50/papers/49-50-pointwise-signs.pdf) and the signed transfer of [Note 53](../notes-52-53/ExactProfiles-53.md). Their source hashes are recorded in the paper. Stand-alone copies of this directory do not duplicate those papers.

The [balanced proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794) and [separated split](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933) are prior project work. The typeset paper adds explicit comparisons with [Aquila, §9](https://hexagonmath.org/pdf/2611.01098v1) (one reflected-prime row under a square weight) and [Gorodetsky–Grimmelt, Q. J. Math. 75 (2024), 695–713](https://arxiv.org/abs/2307.13585) (the $2^{\omega(n-p)}$-weighted Gaussian law). Neither is cited as giving a two-sign B22 count. See also the paper for Ford, Granville–Koukoulopoulos–Maynard and Mastrostefano.

This is an AI-assisted paper argument with two separate AI mathematical reviews of the draft at SHA-256 `0111878c67202c8c6f8944c3f35e816b34fffbb005cd612063108eec3ffdce46`. It has not been refereed by a journal or verified in Lean. This directory is neither an official workbench submission nor a points award.

## Checks

```sh
sha256sum -c SHA256SUMS
python3 check_signs.py
pdflatex -no-shell-escape -halt-on-error OppositeSigns.tex
```

Use Python 3.9+ and, for optional PDF rebuilding, standard TeX Live. The script checks the reviewed source hash and small exact forms of (7), (18), (24) and (27), including the geometric tail in (27). It does not verify the analytic estimates. Check the hashes before rebuilding; fresh PDFs may have different metadata.
