# 约数和的四个指数 / Four exponents for localized oscillations on divisors

[中文一页导读](FourExponents-Guide-CN.pdf) · [English paper](FourExponents.pdf) · [TeX](FourExponents.tex) · [冻结稿](FourExponents-59.md)

在一个整数的约数里，挑出落在某个区间内的约数，按莫比乌斯函数记分，再取总分的绝对值。每个整数都可以自己挑区间，限制的是右端与左端的比值。尽管把这个限制放宽后可以拿更高的分，**二阶及以上各阶矩的对数主指数并不因此增加**。这和把上限事先定好的 [第 58 稿](../note-58/) 是两个问题。

## Formula

Let $\Delta_V(n,f)$ be the supremum of the absolute value of the divisor sum of $f$ over $u<\log d\le u+v$, varying **both** $u$ and $0\le v\le V$. For fixed real $s=2t\ge2$, $D=\log X$ and $V\ge1$, the result is

$$
\sum_{n\le X} g(n)\Delta_V(n,f)^s
= X D^{M-1+o(1)}\min(V,D)^{(W-M)_+}.
$$

Theorem 1 gives a separate lower bound with no loss, also on squarefree integers, and explicit subpower losses on the upper side. Here $y_\theta$ is the weighted prime density of the value $\theta$ of $f$ under (1), $y=\sum y_\theta$, $W=\sum y_\theta|1+\theta|^s$, and $C_s=\Gamma(1+s)/\Gamma(1+s/2)^2$. The four powers are

$$
M=\max\{y,\ 2^t y-t,\ C_s y-s+1,\ W-s\}.
$$

The Möbius function has $W=0$. In contrast a real character with balanced prime weights has $W=2^{2t-1}y$. For $t=2$, the sharp large-weight threshold in (4) is $4/7$.

## References and scope

* [De la Bretèche and Tenenbaum, corrected author copy](https://tenenb.perso.math.cnrs.fr/PPP/Delta%28n%2Cchi%29.pdf), p. 4: §1 gives the threshold for the power in (1.6) on the real-character class with $z\le0$. Attainment is **within that class**, not for every bias. The upper power of (1.5) is not optimal on its growing branch. These comparisons concern powers, not leading constants.
* The Möbius moving-length dependence differs from the lower term in [Lartaux, arXiv:2003.04209v1, Theorem 1.12 and Remark 4.2](https://arxiv.org/html/2003.04209v1#S1) and his [thesis, Theorem 1.1.14 and Remark 1.4.2](https://www.imj-prg.fr/theses/pdf/alexandre_lartaux.pdf), when uniform in $V$. Section 6 includes an independent Fourier smoothing check at $t=y=1$. The issue concerns the reciprocal zeta function, not a nonprincipal character. The comparison is restricted to those two texts. We have not checked the journal edition.
* This is an adjacent single-variable result, not the signed two-label B22 estimate, a Goldbach proof or a workbench submission.

## Checks

This AI-assisted paper draft received two independent AI mathematical checks at SHA-256 `79858251a20951e727826bcf56704939690430c004ab0e082132975e805e53a1`. The typeset §6 identifies the squarefree scope of the Fourier product, includes the interior example $V=D^{0.9}$, and specifies the version distinction and links. No formal Lean verification or journal peer review.

```sh
sha256sum -c SHA256SUMS
python3 check_hooley.py
pdflatex -no-shell-escape -halt-on-error FourExponents.tex
```

Use Python 3.9+ and, for the optional PDF rebuild, TeX Live. Check the hashes before rebuilding. The script checks the frozen source, finite interval and prime-adjoining identities, integer-order exponents and the two interior example comparisons. These checks do not establish the analytic estimates.
