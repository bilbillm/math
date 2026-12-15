# 随机删掉一部分数，乘积还会重复吗？ / Random product sets

[一页中文导读](RandomProducts-Guide-CN.pdf) · [English paper](RandomProducts.pdf) · [TeX](RandomProducts.tex) · [审查底稿](RandomProducts-54a.md) · [所用的第 54 稿](../multiplication-table/)

想象两袋数字卡片，各自随机删掉一部分。我们从绿袋取两个数、棕袋取一个数相乘。如果绿袋里的 2 × 6 与 3 × 4 已经给出相同答案，那么不论它们接着乘同一个什么数，都会继续重复。因此，要预测三个数的乘积有多少种，光看三数整体的重复程度还不够，还得看它们的子组合。

第 54a 稿给出一个具体例子：按式 (8) 选取两袋的保留概率，绿袋两数与全部三数的两道门槛各有约一半的通过率。因为共用了绿袋的两个数，两道一起通过的比例不是 25%，而是约 **40.2%**。它对应不同乘积数占候选取法数的极限比例，绿袋内部调换顺序不另算一种。这个比例只属于该例的临界设置。

## Statements and scope

- For a fixed number of factors, integer populations with comparable logarithmic caps, independent retention by color and repeated slots of the **same** color sharing the **same** set, Theorem 1 gives an additive approximation in probability to the fraction of distinct outputs. Its main term combines a finite permutation correction with a joint Gaussian probability for all subproducts of two or more factors. The formula allows a moving lower cutoff on prime factors and requires each expected set size to diverge.
- Theorem 2 concerns a **planted**, distinct-valued sample. It gives an exponential error tail for log multiplicity around a maximum over subproducts. For an ordinary random set followed by a uniform tuple the comparison is in total variation with an additional vanishing error. The distinct-product formula is not a relative asymptotic when its leading term tends to zero.
- [Cilleruelo–Ramana–Ramaré and Sanna, Theorems 1.1 and 1.2 there](https://arxiv.org/abs/1909.05188) give sufficient sparsity criteria; the repeated-color model is prior. Sanna allows more disparate side lengths. [Mastrostefano](https://arxiv.org/html/2005.04663v2) already gives the sharp ordinary, two-slot, one-color maximality threshold. Even the ordinary equal-side two-slot one-color critical Gaussian profile follows from that paper with short additions; it is not claimed as new here. In fact his (5.8)–(5.11) together with the elementary reciprocal bound of Note 54 (12) put $\log M-Y$ at $o_{\mathbb P}(\sqrt{\log L})$ under the tuple law (a fixed small-prime valuation is tight). His expected-size formula (4.1), normalized by the expected number of unordered tuples to leading order, then averages $(1-(1-p^2)^{M/2})/(p^2M/2)$ up to a negligible diagonal correction. This becomes a step function on the normal scale; toggling one inclusion changes at most $|A|+1$ products, giving concentration by the independent-resampling variance inequality. See also his §6. Here the emphasis is on the joint subproduct transition, unequal thinning with shared colors, the permutation correction, the moving rough cutoff and the planted log-multiplicity tail.

AI-assisted paper argument checked in two separate AI mathematical reviews. This is neither human peer review nor formal verification. This companion belongs to multiplicative number theory, not the pointwise B22 estimate. It is not a workbench submission or a points award.

## Reproduction

The reviewed SHA-256 is `7e4c4cf3866504dc7e850dce42f5d080fdb69584e5cf6bc60d761537f5c5db42`. The required deterministic multiplicity result is in [Note 54](../multiplication-table/Multiplicity.pdf), source SHA-256 `d2e9810dcdb0b95eed8288b398e29880cb876c8a60034bdee4a4eaaf21e3380e`. A stand-alone archive of the present directory does not duplicate that paper.

From this directory, with Python 3.9+ and standard TeX Live for the optional rebuild:

```sh
sha256sum -c SHA256SUMS
python3 check_random_products.py
pdflatex -no-shell-escape -halt-on-error RandomProducts.tex
```

The script checks the source hash, exact identities for all 4,096 pairs of random subsets of six values, and cancellation of already exposed colors. Finite checks do not prove the limit theorem. Check the distributed hashes before recompilation; a fresh PDF may have different metadata.
