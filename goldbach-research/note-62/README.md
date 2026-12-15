# 扩大 B22 中可排除的频率范围 / Enlarging the deleted arcs

[一页中文导读](Annulus-Guide-CN.pdf) · [English paper](Annulus.pdf) · [TeX](Annulus.tex) · [Frozen proof](Annulus-62.md)

对每个充分大的偶数，B22 两种原始积分都可以再去掉一片频率。原先标出分母不超过 $n^{1/3}$ 的既约分数，在各点周围画一小段；现在分母上限可以提高到 $n^\kappa$，其中 $1/3<\kappa<2/5$ 固定，例如 $0.39$，旧分数周围的小段也扩大。新加区域中的各项带原来的正负号相加，总影响比 $n$ 低一个固定幂次。

**适用范围：** 不改短因子范围、分离条件、动态截点或偏移。结论针对未另加筛选的原始积分，不能据此与[第 61 稿](../note-61/)的额外筛选叠加。指数不是完成比例。剩余区域上的逐个偶数抵消仍然没有证明。

## Statement

Let $W(D,B)$ be the union, on the circle, of intervals of radius $B/(sn)$ about the reduced fractions $r/s$ with $1\le s\le D$. Put $Q=\lfloor n^{1/3}\rfloor$, $H=256Q\lfloor\log_2(n+2)\rfloor^2$ and $K=\lfloor n^\kappa\rfloor$. For each fixed $1/3<\kappa<2/5$, the signed contribution of

$$
W(K,K)\setminus W(Q,H)
$$

is $O_\kappa(n^{1-c_\kappa})$ for some $c_\kappa>0$, for every sufficiently large even $n$. Theorem 1 covers independent choices of the von Mangoldt and bilateral Vaughan weights on the two sides, with interval gates on the two labels and the log ratio. This includes both original separated deep sums. The estimate concerns the integrated signed sum, not the sum of absolute values. The endpoint $2/5$ is not included.

The proof uses a common-divisor refinement of the hybrid large sieve, conductor pairing, and the [Petrow–Young Weyl bound, Theorem 1.1](https://arxiv.org/pdf/1908.10346v3#page=1). It uses neither marking nor a Dirichlet critical-line theorem. See also [Note 51](../note-51/), [Note 61](../note-61/), the upstream [Vaughan split](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933), and Liu's earlier enlarged-arc work for Waring–Goldbach ([I](https://doi.org/10.1134/S0001434610090129), [II](https://doi.org/10.1134/S0081543812010154)).

## Review and reproduction

AI-assisted paper draft. Two independent AI paper reviews passed on the frozen Markdown SHA-256 below. These checks are not journal peer review, Lean verification, an official submission or a points award. The remaining B22 problem and the Goldbach conjecture are not proved here.

`8c64eaed6d1f7be8390164a10a36cde35bdf87f37ca75940f0226bb3c3bc5d9d`

From this directory run:

```sh
sha256sum -c SHA256SUMS
python3 check_annulus.py
pdflatex -halt-on-error Annulus.tex
pdflatex -halt-on-error Annulus.tex
```

The Python script uses the standard library (Python 3.9+) and checks small exact examples of spacing, conductor divisibility, nonunit splits and exponent margins. It does not certify the analytic argument. Check hashes before rebuilding, since PDF byte streams depend on the local TeX installation.
