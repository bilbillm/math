# 按真实分数筛选 / Clipping actual weights in the B22 deep integrals

[中文一页导读](ActualClip-Guide-CN.pdf) · [English paper](ActualClip.pdf) · [TeX](ActualClip.tex) · [Proof source with dependency note](ActualClip-61.md)

[第 60 稿](../note-60/)像是按箱查行李：箱内最重物品的估算上限超标，就拿走整箱。第 61 稿保留前面的标记筛，但第二步可以逐件称重，**只去掉实际超标的项**。即使旧方法整箱删去的影响很小，也不能直接推断只删其中几项的影响小，因为同箱内可能有正负抵消。

## The result

For every sufficiently large even $n$, first discard the marked pairs, then keep precisely the remaining pairs satisfying

$$
 |\alpha(a)|,\ |\alpha(b)|\le(\log n)^{\gamma_1+\eta},\qquad
 |\alpha(a)\alpha(b)|\le(\log n)^{\gamma_2+\eta}.
$$

Here $\gamma_1\simeq 0.57023508$, $\gamma_2\simeq 0.68986794$ and $\eta>0$ is fixed. The total change is $O(n(\log n)^{-c})$ for some $c>0$ in the prime equation **and in both original separated B22 integrals**, with zero offset included. The prime/deep comparison for the retained terms here is also at this precision; Note 60 has stronger comparison precision for its different, profile-based test.

* Theorem 2 bounds the tails on a given pair of unmarked sets, allowing arbitrary bounded single-side factors and a fixed number of order comparisons. Theorem 3 controls the dyadic bilinear sum by the weights' absolute masses on divisibility classes. These are signed estimates, not absolute summation inside the integrals.
* Note 60's lower bounds concern the two separate physical masses on actual prime pairs for almost all even targets. They do not establish signed sharpness. No endpoint claim is made. The remaining signed, clipped sum still needs an $o(n)$ estimate for every large even target.

## Dependency clarification / 依赖说明

新证明控制的是**已有标记筛之后**的超限项。这部分不需要狄利克雷临界线定理。把它和前一步合起来从原算式出发时，标记筛用到了上游引用的这一定理。另一个从积分式转到素数等式的步骤用的是经典 ζ 估计。

* The new post-marking tail bound, including (4), (6), (8), (19), does not require a Dirichlet critical-line theorem. The preliminary marked deletion in (3) imports [Note 53, Corollary 2](../notes-52-53/ExactProfiles-53.md) and the upstream Lean marked-row theorem. Its proof **uses** the established primitive Dirichlet critical-line theorem by Levent Alpöge with Claude, through its migrated Lean source. No further zero hypothesis is imposed. We have not rebuilt that external proof.
* Source at the Goldbach project pin `0289fff902`: [marked row](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/ShortWindowScales.lean#L1569-L1592) → [two Chowla inputs](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/B22BalancedShortFactorResidual/ShortWindowScales.lean#L1394-L1396) → [major-arc bilinear form](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/ChowlaMajorArcBilinearForm.lean#L2549-L2556) and its [rough Möbius input](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/ChowlaMajorArcRoughMoebius.lean#L6-L22) → [migrated theorem in Main](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L1-L22), via `New.grh`. See the [module mapping](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/lakefile.toml#L34-L41). The bilinear form uses the critical-line input directly as well as via the [rough bound](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0289fff902091c3fd642b3aa24edab05cd260261/lean/Conjectures/Goldbach/ChowlaMajorArcRoughMoebius.lean#L655-L675). The separate unfiltered comparison uses the classical Vinogradov–Korobov estimate for zeta through [Note 52](../notes-52-53/GcdScreen-52.md).
* This distinction also clarifies earlier descriptions. The unmarked dyad estimate (8) and the separate physical sign witnesses in [Note 50](../notes-42-50/papers/49-50-pointwise-signs.pdf) do not require the imported critical-line theorem. Neither do the single-pair bound (3) or the profile comparison in Theorem 1 of Note 53. But wherever a result discards the marked terms via that row theorem, including in Notes 50, 52–53 and 60, it inherits the marked proof's dependency. Earlier statements of independence should be read accordingly.

## Verification

The AI-assisted paper proof received two independent AI mathematical checks at SHA-256 `0fb8d0ea806215ddd229c5f279c9aa1aa7af36b49f1c28ca67348301a29134fa`. This release changes only the abstract's dependency wording and adds a source note at the end, without changing the proof or results. Its Markdown SHA-256 is `97179c1e3a80bbb19cb4b05b8eb8c4f5abe985ef0a49161add4f83d5d6beb683`. The script verifies that reversing just those two changes recovers the exact reviewed source.

```sh
sha256sum -c SHA256SUMS
python3 check_clip.py
pdflatex -no-shell-escape -halt-on-error ActualClip.tex
```

Use Python 3.9+; TeX Live is optional for a rebuild after the hash check. Rational checks cover exponent margins, sieve means, primitive projections and conductor-pair counts. They do not certify the analytic arguments. This paper is not a full Lean formalization, a journal peer review, a Goldbach proof or a workbench submission.
