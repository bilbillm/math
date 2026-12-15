# 第 51 稿：把深弧余项换成格点计数

[一页中文导读](B22-Lattice-Bridge-Guide-CN.pdf) · [英文论文，8 页](B22-Lattice-Bridge.pdf) · [TeX](B22-Lattice-Bridge.tex) · [复核原稿](LatticeBridge-51.md)

可以先看一道小题：把 52 拆成两个正整数，前一个要是 6 的倍数，后一个要是 10 的倍数。左边只有 12 和 42 两种选择。合格的位置每隔 30 个数出现一次，按区间长度估计有 52/30 个，实际个数比预测多 4/15。

第 51 稿把类似的差值乘上各自的权重再相加，得到一笔带正负号的总账。**对每个足够大的偶数，这笔总账都和原来用深弧积分定义的余项足够接近。** 因此，可以把精力放在整数位置和正负抵消上。两种算法相近，不代表这笔总账本身已经足够小。后者仍是 B22 路线上待解的一步。

## What the estimate compares

- Theorem 1, (1)–(4), treats sums and differences with six interval tests. For separated divisor and prime coefficients it compares the deep integral D to the lattice error P − V, with error at most n^(239/240 + ε) E₁ E₂ up to a constant depending on ε. Here Eⱼ = 1 + Dⱼ n^(−1/16); the bound is not sublinear for all allowed lengths Dⱼ. The reference keeps the actual primes. No zero hypothesis is used.
- Corollary 2, (5), takes the original cutoffs, with intervals in the two labels and their log ratio. The comparison errors are n^(239/240 + ε) for the Mangoldt version and n^(255/256 + ε) for the Vaughan version. Only the latter uses the earlier mixed-term estimates. It does **not** assert their six-coordinate extension.
- For the full separated gate this is an equivalence of two remaining small-error problems, not a pointwise bound of that strength on P − V. [Note 45](../notes-42-50/papers/45-lattice-volume.pdf) gives an averaged bound for a different uniformity class. [Notes 49–50](../notes-42-50/papers/49-50-pointwise-signs.pdf) concern restricted moving windows.

## Evidence and provenance

This is an AI-assisted paper argument. Two separate AI mathematical reviews checked the same [frozen text](LatticeBridge-51.md), SHA-256 `d105e4839429b4922852a462e15629c37f2cb44951233699cc19b8c097a86804`. They covered the high-denominator interpolation, adaptive subdivision, alias spacing, resonance sum and its real-volume boundary error. These checks are not journal review or a Lean formalization of this paper. The TeX version typesets the frozen mathematics; the number (8) applies to the entire group of three inequalities.

The [upstream project split](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933) predates this note. Section 8 uses the separated-label bounds before the final gate in the earlier local Lean proof `B22SeparatedVaughanMixed.lean`: `B22Waves.J_one`, `J_two`, `J_swap` and the pairing used in `B22Pass.finite_bound`. The proof is identified by its full SHA-256 in the paper. It is not bundled here. Sections 2–7 rederive the analytic estimates they use. The paper credits the earlier framework (Note 04) and the Ramanujan-sum literature; see its last page for source identifiers and scope.

This is a research archive, not an upstream submission, an award of points, or a proof of Goldbach. No new license is granted here. The reading guide uses embedded subsets of [Noto Sans CJK](https://github.com/notofonts/noto-cjk) under the SIL Open Font License.

## Reproduce

Run in this directory with Python 3.10+ (standard library, assertions enabled). The script checks the reviewed hash, finite congruence counts, Ramanujan identities, resonance tests and rational exponents. It does not test asymptotic bounds. For the English PDF use pdfLaTeX twice.

```sh
sha256sum -c SHA256SUMS
python3 check_lattice.py
pdflatex -halt-on-error B22-Lattice-Bridge.tex
pdflatex -halt-on-error B22-Lattice-Bridge.tex
```

The checksum verifies the supplied PDFs. Recompilation in other TeX environments may change the PDF bytes.
