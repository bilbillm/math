# 第 52–53 稿：把整笔余项按因数拆开

[两页中文导读](B22-GCD-Profiles-Guide-CN.pdf) · [英文稿，14 页](B22-GCD-Profiles.pdf) · [TeX](B22-GCD-Profiles.tex) · [第 52 稿](GcdScreen-52.md) · [第 53 稿](ExactProfiles-53.md)

试把一个偶数拆成“标签 × 素数 + 标签 × 素数”。例如 292 = 6 × 17 + 10 × 19。当两个素数都大于两个标签时，标签彼此的最大公因数、每个标签跟目标的最大公因数，这三个数一定相同。这个例子里都是 2。

原题用的积分会把没凑到目标的项也算进去。这时上面的简单规则未必成立。**第 52 稿证明，可以从积分中剔除不合规则的组；即使每组都挑最不利的窗口，再把各组误差的绝对值相加，总误差仍比目标小一个幂次。** 共同的数大于 1 时，窗口长度可以逼近覆盖整题所需的尺度，但仍未达到端点。

第 53 稿进一步记下两个标签中每个小素因子出现了几次。分到这么细，仍能控制积分和真实拆法之间的总误差。这使得一种已有的消去方法可以直接用到原积分上。现在能拿掉所有至少一边被标记的项，**还要证明剩下的正分和负分在整个范围内抵消得足够多。**

## Precise scope

- **Note 52, pp. 1–8.** With the two original long weights, strict cutoffs and offset zero retained, the sum of classwise maximal errors after the periodic-mean correction is at most a constant times n^(599/600 + ε) for every fixed ε > 0. This also bounds the off-diagonal part without correction. The uncorrected comparison on all classes has a stretched exponential saving in log n. For common gcd g > 1 the signed bound is o(n) for log-ratio windows of length (log n)^η with fixed η < 1, after summing over g. This is not an endpoint assertion.
- **Note 53, pp. 9–14.** Equation (1) compares the deep sum with the physical coefficient in total variation over both exact prime profiles and the label gcd. The primes may lie below exp((log n)^ρ) for fixed ρ < 1, or divide n. Equation (2) gives a larger admissible range with a weaker saving. Each cell can choose its own three interval tests. Equation (13) discards the marked part on the full separated region. It does not estimate the signed double-unmarked part. The single-pair estimate (3) uses an envelope for arbitrary complex sequences; the transfer and deletion results require the specified weights.
- Both estimates apply at every sufficiently large even target. No zero hypothesis is assumed. The [lattice bridge](../note-51-lattice-bridge/B22-Lattice-Bridge.pdf) and [rough windows and prime-pair signs](../notes-42-50/papers/49-50-pointwise-signs.pdf) supply earlier arguments. The [marked-row argument from Note 31](Marked-31-excerpt.md) is included for reference.

## Audit and attribution

Two independent AI mathematical reviews checked each frozen text: [52](GcdScreen-52.md), SHA-256 `329c3eb4673334c686b2afe6c67d334a2c2a10080335ba1f9c6873624d3cfc0d`, and [53](ExactProfiles-53.md), SHA-256 `0c361573ada7d91c076918c7cc2805c65675950439e53456ceb597add253b3ff`. The checks covered the gcd-sensitive comparison, periodic means and simultaneous marked-row argument in 52; the lifted coprime numerators, progression energy, profile inversion, tail estimates and transfer in 53. These are AI-assisted paper arguments, not journal peer review or full Lean verifications.

The [project decomposition](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933) and [skayla2007's balanced short-factor proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794) predate these notes. The latter supplies the marked-row theorem and method. The earlier mixed-term estimates used for the Vaughan comparison are identified in Section 8 of Note 51. See also the distinct [denominator-gcd argument](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7086) and [B23 work](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9244). No upstream implementation is reproduced here.

This is a research archive, not a proof of Goldbach, a completed B22 submission or a points award. No new license is granted here. The guide uses embedded subsets of [Noto Sans CJK](https://github.com/notofonts/noto-cjk) under the SIL Open Font License.

## Reproduce

Use Python 3.10+ (standard library) for hashes, small finite examples, Möbius identities, residue lifts and the rational exponent ledger. These tests do not verify the analytic estimates. To recompile the English paper, use pdfLaTeX twice. The checksums are for the distributed files; TeX environments may produce bytewise different PDFs.

```sh
sha256sum -c SHA256SUMS
python3 check_profiles.py
pdflatex -halt-on-error B22-GCD-Profiles.tex
pdflatex -halt-on-error B22-GCD-Profiles.tex
```
