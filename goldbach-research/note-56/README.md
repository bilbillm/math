# 临界点的二重对数因子 / The critical log-log factor

[中文一页导读](CriticalFactor-Guide-CN.pdf) · [English paper](CriticalFactor.pdf) · [TeX](CriticalFactor.tex) · [冻结稿](CriticalFactor-56.md)

把一个整数不超过指定上限的约数按 Möbius 函数赋予 $+1,-1,0$，求和，再把和的绝对值取 $s$ 次方。我们问的是：在很多整数上取平均，结果有多大？

[Wren Aquila 的预印本 v1](https://hexagonmath.org/pdf/2611.01098v1#page=2) 给出了主要幂次，并在[第 27 页 §11.3](https://hexagonmath.org/pdf/2611.01098v1#page=27)明确留下临界点的二重对数因子。设 $Y$ 取约数上限 $R$ 与 $X/R$ 的较小者，$X$ 为样本上限。在临界阶 $s_*\approx1.0575$，除去已知主因子后，原有上下界相差约 $\log\log Y$ 倍。第 56 稿把下界提高到上界的量级，即 $1/\sqrt{\log\log Y}$。这里得到的是上下界相差常数倍，不是精确的首项常数。

## What is proved

Write $l=\log Y$, $\lambda=2^{s/2}$ and $s_*=2\log(1/\log 2)/\log 2$. For each fixed $s_*\le s\le2$, the mean of $|M_R|^s$ has order $l^{\lambda-1-s/2}$, with the additional factor $(1+\log l)^{-1/2}$ at equality. The new lower bound uses a Poisson walk with a curved lower boundary, an upper restriction at its other end and a signed four-frequency coefficient estimate. It retains the walk's survival probability in both the second and fourth moments.

* Ordinary integers: all cutoffs with $Y\to\infty$, including the square root.
* Reflected primes $X-p$: $X$ even, prime divisors in a fixed finite set; fixed shifted primes $p+d$: $d$ a fixed nonzero even integer. In both cases $Y\le X^{1/2-\epsilon}$ for fixed $\epsilon>0$.
* Either sign separately is covered on ordinary integers and on direct prime rows. At the complementary cutoff on prime rows the one-sided lower bounds retain the factor $\mu(n)$ on squarefree partners. There is no claim about the individual signs there without that factor.
* Theorem 2 also estimates two integrated harmonic moments. These are one-label results relevant to the short weights in B22, not the pointwise two-label estimate, a proof of Goldbach or a workbench submission.

## Prior work and verification

The matching **upper** estimate is imported from Aquila v1, Theorem 1 for integers and reflected primes and the end of §7 (p. 13) for fixed shifts. The numerical exponent of the first logarithm, the unsigned interval precedent of [Ford–Gabdullin–Pratt](https://arxiv.org/abs/2611.15534), Aquila's frequency analysis and the prime-row sampling devices are all prior. See the paper for the exact comparisons and other sources.

This AI-assisted paper draft had two separate AI mathematical checks at SHA-256 `540b1232bb864ee5b9c98c9fb1df6a4003d52a17439a57687c2c52ccb5410005`. The PDF and TeX clarify the attribution in §1 and that only the moving cutoff creates partner-variable knots in §7. No journal peer review or formal Lean verification is claimed.

```sh
sha256sum -c SHA256SUMS
python3 check_transition.py
pdflatex -no-shell-escape -halt-on-error CriticalFactor.tex
```

Use Python 3.9+ and, for optional PDF rebuilding, standard TeX Live. Check hashes before rebuilding the PDF. The script checks the source hash, finite cyclic-start identities, the local four-frequency polynomial, a coefficient majorant and endpoint conventions. It does not test the analytic estimates.
