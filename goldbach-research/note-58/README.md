# 高阶矩的第二次转折 / A second moment transition above order two

[中文一页导读](AboveTwo-Guide-CN.pdf) · [English paper](AboveTwo.pdf) · [TeX](AboveTwo.tex) · [冻结稿](AboveTwo-58.md)

给定上限 $R$，把整数 $n$ 不超过 $R$ 的约数按莫比乌斯函数记分，再把总分 $M_R(n)$ 的绝对值取 $s$ 次方，在样本中求平均。次数越高，大幅波动的影响越大。

[Wren Aquila 的预印本 v1，§11.5](https://hexagonmath.org/pdf/2611.01098v1#page=29) 把三阶的主指数夹在约 0.3284 和 0.4641 之间。第 58 稿得到的指数是 $32/(3\pi)-3\approx0.39530545$。更一般地，二阶以上存在两种竞争的增长规律，交点约为 **2.78632566**。恰在交点时，还要乘一个二重对数。

## Results

Put $Y=\min(R,X/R)$ and $C_s=\Gamma(1+s)/\Gamma(1+s/2)^2$. For each real $s>2$ the mean absolute moment has order

$$
(\log Y)^{\max(2^{s/2}-1-s/2,\ C_s-s)},
$$

with an additional factor $\log\log Y$ at the unique crossing above two. This is an order up to constant factors, not an asymptotic constant. Equations (1) and (2) cover a varying order on compact subsets of $(2,\infty)$, including the crossover window.

* Integers: all cutoffs with $Y\to\infty$, including $R=\sqrt X$.
* Primes: $X-p$ for even $X$ supported on a fixed finite prime set, or $p+d>0$ for fixed nonzero even $d$. Both require $Y\le X^{1/2-\epsilon}$. Either physical sign is covered separately at the direct cutoff. At the complementary cutoff on prime rows the one-sided statements are for $\mu(n)M_R(n)$, not the original signs.
* Theorem 2 gives harmonic moments of integrated divisor profiles. The estimate in this note concerns one divisor sum. It does not prove the pointwise two-label B22 estimate or Goldbach, and is not a workbench submission.

## Comparison and checks

Aquila's (FS6) already gives the first lower branch. [Granville, Koukoulopoulos and Maynard, Theorem 1.3](https://arxiv.org/html/1606.06781v4#S1.SS4) give even moments in their model with a leading constant. Their [Theorem 10.2(b)](https://arxiv.org/html/1606.06781v4#S10.SS2), with $A=0,v=1$, gives an even-order upper bound for all $X\ge R$, with a power of $\log\log R$ lost and in terms of $R$. [De la Bretèche and Tenenbaum](https://doi.org/10.1112/jlms/jdr058) use $C_s$ in (1.13) and study a related short-interval supremum. The paper credits these precedents, including Aquila's prime sampling and arithmetic transfer.

This AI-assisted paper draft had two independent AI mathematical checks at SHA-256 `6f675cc524325d1fc35f822372d6b292cc0c949e74bb445e67bfacd5c16c5e98`. The typeset version specifies the additional GKM comparison, takes $0<c<1$ in the sign construction and expands the diagonal error estimate. There is no formal Lean verification or journal peer review.

```sh
sha256sum -c SHA256SUMS
python3 check_above_two.py
pdflatex -no-shell-escape -halt-on-error AboveTwo.tex
```

Use Python 3.9+ and, for optional PDF rebuilding, TeX Live. Check the hashes before rebuilding. The script checks the frozen source, finite Fourier coefficients, signed lifts and endpoint conventions. Its numerical illustrations are not a verification of the analytic estimates.
