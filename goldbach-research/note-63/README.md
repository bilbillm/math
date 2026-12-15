# 各种分母一起处理 / An all-scale restriction for B22

[一页中文导读](AllScales-Guide-CN.pdf) · [English paper](AllScales.pdf) · [TeX](AllScales.tex) · [Frozen proof](AllScales-63.md)

把 0 到 1 首尾相接，在每个既约分数 $r/s$ 附近圈一小段，半径是 $\Delta/s^2$。分母可以一直取到目标偶数 $n$。这些小段会重叠，证明要保证同一个位置只算一次。对每个充分大的偶数，B22 两种积分在原来范围之外、这次新圈出的部分，保留正负号相加后的总影响都可以压得很小。

结果能和[第 61 稿](../note-61/)的实际权重筛选合用。若改用[第 62 稿](../note-62/)的画法，分母指数可从严格小于 $2/5$ 推进到严格小于 $1/2$，代价是这次用到了外部狄利克雷临界线定理 [D]。剩下的部分仍可占圆周几乎全部长度；其中的逐个偶数抵消没有证明。

## Exact scope

Write $L=1+\log n$, $Q=\lfloor n^{1/3}\rfloor$, $H=256Q\lfloor\log_2(n+2)\rfloor^2$. Let $W(D_0,B)$ denote the union of arcs of radius $B/(sn)$ around the reduced fractions with $s\le D_0$, and $W=W(Q,H)$. Write $\mathcal G_\Delta$ for the union of the arcs of radius $\Delta/s^2$ with $s\le n$. Using [D], Theorem 1 gives

$$
 |D(\mathcal G_\Delta\setminus W)|\ll_j n\sqrt{\Delta}\, L^{50+j},
 \qquad n^{-1/1024}\le\Delta\le 1/8 .
$$

Here $D$ is the **signed** integral in §1. Its remaining domain is exactly the set where $s\lVert s\theta\rVert>\Delta$ for every $1\le s\le n$, with the norm denoting distance to the nearest integer. Taking $\Delta=L^{-2(J+50+j)}$ gives error $O_j(nL^{-J})$ for any fixed $J>0$.

* Each side independently allows the von Mangoldt or the bilateral Vaughan long weight with the original moving cutoffs. Short coefficients are individually divisor bounded. This includes the original deep sums, with either strict orientation of the separation test.
* The two-label gate can be a conjunction of at most $j$ comparisons between functions of the separate labels. Individual label filters cost no comparisons. For bounded unions use inclusion-exclusion: count **all comparisons in each intersection** for the logarithmic loss, and use the largest such count. This handles Note 61's product and orientation tests, not arbitrary pair masks. It does not reprove the preliminary marking or clipping.
* Corollary 2 proves a separate power saving for $D(W(K,K)\setminus W)$, $K=\lfloor n^\kappa\rfloor$, for fixed $1/3<\kappa<1/2$. Signed estimates do not follow just by inclusion. Corollary 3 gives the corresponding union formula for the ordinary ordered von Mangoldt convolution, including prime powers. There is no new classical exceptional-count or mean-square exponent here.

## Inputs and related work

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) for the same pinned commit. We rely on this external input and did not rebuild it. That verification does not cover this B22 application.
* [Liu, Liu and Wang (1999), Theorem 2, Lemma 1 and (2.7)](https://www.numdam.org/item/JTNB_1999__11_1_133_0.pdf#page=4) already obtained a nearly square-root rectangular major-arc theorem under GRH for the ordinary weight and a local single-character estimate. In the range of Lemma 1 take their parameter $Q_{\rm there}=s/\Delta$. See also [Zhou, Zou, Yang, Miao and Yang, §2](https://hexagonmath.org/pdf/2612.01454v1#page=1) and §3 of the earlier project draft on the moving B22 mean square (Note 30). The present focus is one overlapping union across scales, with weighted labels and both moving cutoffs, not a new basic local prime estimate.
* [Upstream bilateral split](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933), [Note 61](../note-61/), [Note 62](../note-62/). The latter avoided [D] in its original unfiltered annulus result.

## Review and reproduction

AI-assisted paper draft. Two independent AI paper reviews passed on the frozen Markdown SHA-256 below. The typeset version makes the intersection-count convention explicit. These checks are not journal peer review, a Lean verification, an official submission or a points award. Neither the full B22 estimate nor the Goldbach conjecture is proved.

`2b2ff9226cf0db4402a4c9a1c4780bfd9357b772f5e649c64b83dd21712d9096`

From this directory run:

```sh
sha256sum -c SHA256SUMS
python3 check_all_scales.py
pdflatex -halt-on-error AllScales.tex
pdflatex -halt-on-error AllScales.tex
```

The standard-library Python script checks small exact cases of the overlap count, complement, Vaughan identity and numerical exponents. It does not certify the analytic argument. Check hashes before rebuilding; regenerated PDF bytes can depend on the local TeX installation.
