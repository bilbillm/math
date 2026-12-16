# 等差数列中的哥德巴赫误差与 B22 / Progression length and the B22 mean square

[一页中文导读](ProgressionLength-Guide-CN.pdf) · [English paper](ProgressionLength.pdf) · [TeX](ProgressionLength.tex) · [Frozen proof](ProgressionLength-83.md)

例如 102、108、114、120、126，每次加 6，一共 5 项。把这样一串目标数上的预测偏差分别平方，再加起来。这份研究给出与项数有关的上界，步长可以任意，取 1 就是连续区间。证明的关键是按步长把频率折到一起，数清折叠后有多少种相遇方式，特别是步长和小因子有公因数时。

设目标数都在 $[N,2N]$，等差数列有 $L$ 项。对原始 B22 的三种带符号余项，平方和的上界为 $N^{7/3}+N^{15/8}\sqrt L$；对普通哥德巴赫的加权计数误差，上界为 $N^{7/3}+N^{19/10}\sqrt L$。前者在 $L\le N^{11/12}$ 时、后者在 $L\le N^{13/15}$ 时，指数都可取 $7/3$。这些上界允许任意小的正指数损失。这里没有降低全区间的 $19/8$，也不能任选同样多个整数来替代等差数列。结果还不能保证每个偶数都有素数拆法。

## Exact scope

* Theorem 1 treats the original separated B22 deep integrals with two von Mangoldt waves, one of each type, or two bilateral Vaughan waves. It includes the moving mask, both physical prefixes and the zero offset. For the record version there is an absolute sum over the three gcd classes, but a quadratic norm on disjoint boxes, **not** an absolute sum over label pairs. Equations (3) and (4) state the dyad and lcm refinement.
* Theorem 2 treats the discrepancy of $ak\pm bj=n$ with the model in (5), including the ordinary ordered Goldbach error for $a=b=1$. The labels go up to $(4N)^{1/3}$, and the physical and auxiliary boxes must be pairwise disjoint. There is no three-gcd refinement for this theorem. In both results lists are fixed across targets, with the activity and complexity rules of §1.
* The bound is a total squared cost, not the whole-interval bound times the relative density. For subsets of a progression one can use the length of a containing progression. Nothing here gives a pointwise estimate on the remaining signed B22 sum.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present Goldbach comparison.
* [Z] The frozen proof cites T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang as in [Hexagon 2612.01454v1](https://hexagonmath.org/pdf/2612.01454v1); their [updated author list](https://github.com/czynb666/goldbach-19-8/commit/af617a84fae60f3c40e6e54e99ffe2a9232678f4) includes Zihan Wang as fourth author. The ordinary $19/8$ bound and the bilinear lattice method are theirs. This note handles the integer collision count after folding by the progression step.
* [S] [Note 64r1](../note-64/), [C] [Note 65](../note-65/), and [G] [Note 66](../note-66/) give the local estimates, common-term projection and three-gcd tests for B22. See also the upstream [bilateral split](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933).
* [A] [Note 81](../note-81/) already gives a qualitative power saving for the ordinary discrepancy on every progression of at most $N^{1-\eta}$ targets, for fixed $\eta>0$. [W] [Note 82r1](../note-82/) handles arbitrary short weights on the full interval. This note gives explicit bounds in the progression length and the two longer $7/3$ regimes. Its ordinary estimate beats $19/8$ only for lengths below the $N^{19/20}$ scale by a fixed power. Section 9 gives the exact inputs and pins.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_length.py
pdflatex -no-shell-escape -halt-on-error ProgressionLength.tex
pdflatex -no-shell-escape -halt-on-error ProgressionLength.tex
~~~

The standard-library script checks alias counting, primitive normals, rank substitutions and projected progression lengths on finite grids. It does not establish the analytic estimates. PDF files may vary with TeX distribution or build date.
