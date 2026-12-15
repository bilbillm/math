# 多小素因子分组 / Aggregating small-prime profiles

[中文一页导读](AggregateProfiles-Guide-CN.pdf) · [English paper](AggregateProfiles.pdf) · [TeX](AggregateProfiles.tex) · [冻结稿](AggregateProfiles-57.md)

把偶数 $n$ 写成 $ap+b\ell$，其中 $p,\ell$ 是素数。给每种写法一个带符号的权重，分别累计正数和负数的绝对值。我们想知道这两笔账何时已经分别足够小，何时必须用到正负抵消。

第 55 稿固定了两边共有的几种小素因子。这里让 $a,b$ **各自至少有一种**不超过 $T=(\log n)^A$ 的小素因子，次数不限。**两边都不能有**落在 $(T,e^W]$ 内的素因子。仍要满足式 (1) 和 (3) 的大小、比例和素数条件。

禁区足够宽时，这一类的两笔账加起来，对每个目标都比 $n$ 小一个量级。到了临界线附近，除去一小批可能的例外，两笔账分别与 $n$ 同量级，首项相同。临界线不是统一常数，它取决于目标能被哪些小素数整除。

## Exact scope

* Each ordered cell records the *full* small-prime parts of the two labels. Formula (5) is an upper bound for every target. The signed estimate (6) holds off a single exceptional set, with intervals allowed to depend on both the cell and the target.
* For $W\ge(\log n)^{1-1/(2\log 2)+\epsilon}$, (7) is an **additive** error estimate, summed after taking the absolute error and the supremum over intervals in each cell. It is not a relative asymptotic in each cell. The relative asymptotic (8) concerns the two unrestricted physical signs, after summation over cells, with the profile and separation conditions retained.
* Theorem 2 identifies the threshold through a conditional second moment. Its two extreme orders both occur outside the exceptional set. The sign split is for the physical prime equation, not for the deep Fourier sums. This result does not establish cancellation for every target at the threshold, full B22 or binary Goldbach. It is not a workbench submission.

## Inputs and checks

[Wren Aquila, v1](https://hexagonmath.org/pdf/2611.01098v1) gives the first absolute moment used here. Note 56 supplies the integrated second moment, **not** its fractional critical case. Note 53 supplies the deep comparison, Note 54 supplies the product-collision estimates, and Note 55 supplies the fixed-radical precedent and circle-method framework. Its Gaussian result for fixed radical across the wider range of $W$ is not replaced by (7). [Brice Pouly](https://hexagonmath.org/pdf/2611.01195v1) studies a single Vaughan remainder at prescribed divisors, including both a shift and even centres. See the paper for the comparison and the prior balanced and separated project work.

AI-assisted research draft. Two independent AI mathematical checks concerned the source at SHA-256 `36e3bb45ee60c7874bb7adbb2c5f845de0d6c63a3cbccd0af0ddb365a70938d1`. The typeset version clarifies partial summation in (20), the fixed-radical comparison and the adjacent work of Pouly. This is a paper proof, not Lean verification or journal peer review.

```sh
sha256sum -c SHA256SUMS
python3 check_profiles.py
pdflatex -no-shell-escape -halt-on-error AggregateProfiles.tex
```

Use Python 3.9+ and, optionally, TeX Live. Check hashes before rebuilding. The script checks the frozen source, local geometric sums, two-bit marginals, totient ratios and the finite divisor identity (19), not the analytic bounds.
