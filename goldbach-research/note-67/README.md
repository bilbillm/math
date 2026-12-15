# 删弧端点留下的偏差 / Why the off-diagonal power is sharp

[一页中文导读](EndpointBias-Guide-CN.pdf) · [English paper](EndpointBias.pdf) · [TeX](EndpointBias.tex) · [Frozen proof](EndpointBias-67.md)

前两稿把一批误差的平方和压在 $N^{7/3+\epsilon}$ 以内。这一稿反过来找到了两组例子，说明**凡是同时覆盖这些子集的上界，主指数就不能统一降到 $7/3$ 以下**。

三元组依次记录 $(a,b),(a,n),(b,n)$，括号表示最大公因数。两个例子都用原来的冯·曼戈尔特权与删弧规则，但另有限定：只取公式 (2) 指定的短因子子表。它们满足原分离条件、两边都没有被标记，真实短权重的绝对值都是 1。

* $(1,3,1)$：目标数是 6 的倍数，子表的总偏差为正。误差平方和至少为常数乘 $N^{7/3}/(1+\log N)^6$。
* $(3,1,1)$：目标数除以 6 余 2，另一子表的总偏差为负。平方和至少为常数乘 $N^{7/3}/(1+\log N)^8$。

这里保留了正负号。偏差来自删去的各段小弧宽度不同，主项相消后还剩端点的贡献。两种符号出现在不同目标和不同子表上。**没有确定最佳对数因子，也没有给全表、另一个长权重或三个公因数都相等的核心类证明这样的下界。**

## Exact scope

For the two fixed label sublists of (2), the signed first moments in (4) have coefficients $36/\pi^2$ and $-66/\pi^2$ multiplying the two reciprocal label masses and the corresponding sum of $\gamma_n^{-1}$. The signs concern different residue classes and different sublists. The result uses the original physical prefixes, moving radii and zero-offset convention. It is not a lower bound on the complete unfiltered deep sum, and is consistent with a pointwise $o(n)$ estimate.

The squared coefficient sum has exponent $7/3$ up to subpower factors. In each construction at least $N^{1-\epsilon}$ targets attain the indicated sign and size in (6), for every fixed $\epsilon>0$ and all sufficiently large $N$. No positive proportion is asserted.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 65](../note-65/) and [Note 66](../note-66/) supply the respective upper exponents. [Note 64r1](../note-64/) supplies the all-numerator estimates through Note 66. The exact source hashes are given in §5. For the marking and amplitude tests see [Note 61](../note-61/).
* Note 38 already bounded the elementary truncated continuous-kernel tail at scale $q/\gamma_n$, and Note 66 showed cancellation after completion of the relevant series. Here the signed contribution of the **uncompleted** endpoints survives, with explicit nonzero constants after averaging and the target-gcd tests. The result concerns the von Mangoldt branch of the B22 setup, not a new classical Goldbach exceptional-set exponent.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_endpoint_bias.py
pdflatex -no-shell-escape -halt-on-error EndpointBias.tex
pdflatex -no-shell-escape -halt-on-error EndpointBias.tex
~~~

The standard-library script tests the rational cutoff table, Euler multipliers, coefficient signs and power margins, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
