# 把原来的双 Vaughan 余项也转成算术和 / The Vaughan transfer

[一页中文导读](VaughanTransfer-Guide-CN.pdf) · [English paper](VaughanTransfer.pdf) · [TeX](VaughanTransfer.tex) · [Frozen proof](VaughanTransfer-70.md)

第 69 稿的两种算术改写，原来只覆盖两边都用冯·曼戈尔特权的情形。这次可以换掉任一边或两边，直接处理原来的 Vaughan 余项。换权造成的差异由公式 (2)–(3) 给出一项显式修正 $\Delta^{ij}$。它只用短因子、对数和整除关系，不再数大素数对。

**覆盖全部三公因数组，包括 $(1,1,1)$。** 扣除修正后，比较误差在整批目标上的均方根上界达到平方根量级，指数允许加任意小的正数。这并不说明原积分或改写后的和式有这么小，逐个偶数上的相消仍待解决。

## Exact scope

In the all-class norm $\mathcal V$ of §1, write $T^{00}$ for the von Mangoldt integral and $T^{11}$ for the bilateral Vaughan integral, keeping the moving physical cutoffs, original arc radii and zero offset. The new correction is **signed**. Each rational center in (3) omits only its own arc, if present. This simplification applies to the correction, not to the original mask.

* For either choice on either side and each $\epsilon>0$, $\mathcal V(T^{ij}-T^{00}-\Delta^{ij})\ll_\epsilon N^{2+\epsilon}$. Before subtraction the bound for the squared comparison is $O_\epsilon(N^{7/3+\epsilon})$.
* Individually the comparison error in $Z_n$ is $O_\epsilon(N^{255/256+\epsilon})$; $\Delta^{ij}$ itself is $O_\epsilon(N^{2/3+\epsilon})$. These are not square-root bounds at each target.
* For the general records, including the actual amplitude tests encoded in [Note 65](../note-65/), the first comparison in [Note 69](../note-69/) becomes $T^{ij}\simeq C+D^\partial+\Delta^{ij}$. On triples not all equal, one also has $T^{ij}\simeq -B+\Delta^{ij}$.
* For the **structured** records of Note 69, the second comparison becomes $T^{ij}\simeq P-B-M+\Delta^{ij}$. Cutoffs and occupancy rules must be common across labels per target, class and side. Cutoffs may vary by divisor position. This does not grant arbitrary label-dependent amplitudes, clipping or record lists.

Here $\simeq$ denotes an error with squared norm $O_\epsilon(N^{2+\epsilon})$. Neither $C$ nor $P-B-M$ is bounded at that scale in this note. No exceptional-set record for classical Goldbach or solution of the pointwise residual is claimed.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 64r1](../note-64/), [Note 66](../note-66/), [Note 68](../note-68/) and [Note 69](../note-69/) supply the analytic and arithmetic comparison inputs. Frozen hashes are in §7. Note 66 already uses the exact free grid and has the mixed pointwise exponent in its scope.
* See also the upstream [Vaughan split, PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933). The additional estimate here is the all-class comparison after the explicit equal-center subtraction. [Droll, 2611.01394v1, §2.2 and Lemma 3.1](https://hexagonmath.org/pdf/2611.01394v1#page=7) already has Ramanujan centering and an ordinary Goldbach comparison; this is not a priority claim for centering.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_vaughan_transfer.py
pdflatex -no-shell-escape -halt-on-error VaughanTransfer.tex
pdflatex -no-shell-escape -halt-on-error VaughanTransfer.tex
~~~

The standard-library script tests the strict Vaughan identity with formal prime logarithms, complete-grid wave coefficients and rational-grid multiplicities, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
