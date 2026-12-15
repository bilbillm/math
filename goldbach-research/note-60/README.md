# 能先拿掉最重的那些项吗？ / Sharp clipping thresholds in the separated B22 residual

[中文一页导读](PeakThreshold-Guide-CN.pdf) · [English paper](PeakThreshold.pdf) · [TeX](PeakThreshold.tex) · [冻结稿](PeakThreshold-60.md)

在分离区间，把偶数 $n$ 写成 $ap+b\ell$，其中 $p,\ell$ 是素数，两个短因子 $a,b$ 按各自的约数得到带正负号的分数。我们想让所有项的带符号总和远小于 $n$。**第 60 稿解决的是，能否先删掉分数极高的一批项。**

删法有顺序：先沿用既有的标记筛，再按小素因子分组，以整组共用的分数上限筛选。留下的每个分数的绝对值不超过 $\log n$ 的约 $0.57023508$ 次方，两分数乘积的绝对值不超过约 $0.68986794$ 次方，两个指数都要加任意固定的正余量。这不包括素数的对数权重。

## Results and limits

* **Every sufficiently large even target.** In the notation of (1)–(7), first retain only pairs of unmarked labels, then apply the envelope conditions $E(a),E(b)\le L^{\gamma_1+\eta}$ and $E(a)E(b)\le L^{\gamma_2+\eta}$ together, where $L=\log n$ and $\eta>0$ is fixed. The total change is $O(nL^{-c})$ for some $c>0$ for each of $P,D^\Lambda,D^V$. The two clipped deep sums agree with the clipped prime sum up to $O_A(nL^{-A})$ for each fixed $A>0$. This comparison uses the profile envelope (3), not an arbitrary cutoff on the exact amplitudes of the full labels.
* **Sharpness on actual prime pairs.** Lower either threshold exponent by any fixed positive amount. For almost all even targets, among the unmarked pairs exceeding that limit in actual amplitude, both the positive mass and the absolute value of the negative mass separately exceed $n$ by a power of $L$. This holds even with coprime labels whose prime factors all exceed $\exp(\sqrt L)$. Theorem 3 gives the tail powers with arbitrary small fixed losses.
* The signed remainder after deletion is still open. No claim is made at either exact endpoint. This is not a proof of B22 or Goldbach, nor a workbench submission.

## Dependencies and checks

The balanced short-factor argument and the separated split are upstream work ([PR 8794](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8794), [PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933)). See also [Aquila, v1, §11.5](https://hexagonmath.org/pdf/2611.01098v1). The proof uses our [almost-all prime-pair estimate](../notes-42-50/papers/49-50-pointwise-signs.pdf), [exact profile comparison](../notes-52-53/ExactProfiles-53.md), [prime line sieve](../note-55/), and [higher](../note-58/) and [maximal](../note-59/) moment estimates. The source lists the frozen dependency hashes.

The AI-assisted proof received two independent AI mathematical checks on SHA-256 `9f13b0adaebf5efc0d9ca851818ca9b56d7013e6a68e6948481c592ecbab8286`. This is a paper argument, not a Lean formalization or journal peer review.

```sh
sha256sum -c SHA256SUMS
python3 check_peaks.py
pdflatex -no-shell-escape -halt-on-error PeakThreshold.tex
```

The Python 3.9+ standard-library script checks the frozen source, certifies numerical brackets by rational intervals, and tests the divisor envelope on finite inputs. This does not certify the analytic proof. For an optional typeset rebuild use TeX Live after checking the hashes.
