# 三个公因数怎样一起用？ / Three simultaneous gcd tests in B22

[一页中文导读](ThreeGcd-Guide-CN.pdf) · [English paper](ThreeGcd.pdf) · [TeX](ThreeGcd.tex) · [Frozen proof](ThreeGcd-66.md)

把两个短因子 $a,b$ 和目标数 $n$ 两两配对，算出三个最大公因数 $r=(a,b),d=(a,n),e_0=(b,n)$。例如 $n=1{,}000{,}000$，$a=42,b=66$，就得到 $(6,2,2)$。上一稿只看后两个数，因此不能把这一组单独放进更强的估计。现在可以了。

**只要三者不全相等**，就有下面两类估计，允许指数加上任意小的正数：

* **许多目标的总量**：每个目标先把各组的大小相加，再平方，从 $N$ 加到 $2N$，上界的指数是 $7/3$。两种长权重可以任意搭配。不同组之间无需靠符号相消。
* **单个目标的上界**：两边都用冯·曼戈尔特权时，指数为 $5/6$；任选两种权重时，一般给出 $255/256$。若只取 $r$ 不整除 $n$ 的类，则任意搭配都有 $5/6$。

这两类更强的上界都不包括 $(1,1,1)$ 等三个数相同的核心类。全部分离类仍保留上一稿的总量节省。证明用到了外部第 384 组定理，没有完成逐个偶数的哥德巴赫证明。

## Exact scope

Use the two signed deep integrals of (1), including the original moving frequency cutoffs and the zero offset. At each target take quadratic variation over disjoint boxes within a class, then add those norms **absolutely between classes**. There is no absolute summation over individual pairs within a class.

* Theorem 1 has a squared upper bound $O_\epsilon(N^{7/3+\epsilon})$ off the diagonal, summed over the closed interval $N\le n\le2N$. The lists may depend on the entire gcd triple, with the uniform polynomial complexity, activation, spacing and divisor bounds of §1. All classes together satisfy (3), and under separation the squared bound in (4) is $O(N^{19/8}\exp(-L^{3/50}/4)L^C)$, with $L=1+\log N$. The additive term of exponent $7/3+\epsilon$ fits here by choosing a fixed $0<\epsilon<1/24$.
* Theorem 2 allows new lists at each individual target. Its first line applies to $r\nmid n$ for any two long weights; its second applies to all off-diagonal triples only for two von Mangoldt weights. The third line uses the earlier mixed exponent $255/256$ for general choices.
* For $r\nmid n$ the full-circle coefficient vanishes. The argument estimates what remains from deleting arcs of unequal radii. For $r\mid n$ one has $r=(d,e_0)$; the proof subtracts the other classes from the two-gcd projection. These steps do not estimate the full diagonal pointwise.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* **[P]** [Note 65](../note-65/) gives the two-target-gcd estimate. **[S]** [Note 64r1](../note-64/) gives the local analytic estimates. Frozen source hashes are listed in §7. The earlier lattice method is due to [Zhou, Zou, Yang, Miao and Yang, Lemma 3.2](https://hexagonmath.org/pdf/2612.01454v1#page=11).
* Note 38 already has a $5/6$ comparison error in its own setting. Note 52 already uses a three-gcd pointwise screen with exponent $599/600$ for its gates without [D]. The mixed exponent itself is not new. For the parent decomposition see [PR 9933](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9933). The [Note 61](../note-61/) marking and amplitude caps are encoded directly via [P], not by using its deletion estimate.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_three_gcd.py
pdflatex -no-shell-escape -halt-on-error ThreeGcd.tex
pdflatex -no-shell-escape -halt-on-error ThreeGcd.tex
~~~

The standard-library script tests finite arithmetic identities and multiplicity bounds, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
