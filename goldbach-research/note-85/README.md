# 哥德巴赫误差的单带比较 / A one-band comparison for the Goldbach error

[一页中文导读](FifthBoundary-Guide-CN.pdf) · [English paper](FifthBoundary.pdf) · [TeX](FifthBoundary.tex) · [Frozen proof, revision 1](FifthBoundary-85r1.md)

把普通哥德巴赫计数换成两组素数乘积的计数，例如 $100=2\times19+2\times31$。每组指定一个较小的素数。第 80 稿让它取自两个范围，分别在 $N$ 的四次方根和五次方根附近。现在只取四次方根附近的素数就够了。正式公式包含对数权重和各自的预测值。

在 $N$ 到 $2N$ 这一段，把两种计数各自偏离预测的量相减，平方后加起来，上界指数低于 $19/8$。因此如果能把模型自身的误差平方和指数压到 $19/8$ 以下，普通计数也可以；反过来也成立。现在降低的是**比较误差**的指数，普通计数自身的全区间上界还没降。

Zhou 等人的公开附件里已经有排除五因子情形的办法。本稿给出另一条证明路线，并写出对第 80 稿和第 82 稿的推论。具体先例和适用范围见下。

## Exact scope

* **Theorem 1 and Corollary 2.** In [Note 82r1](../note-82/), the possible critical short labels can be confined to $[1,N^\eta]\cup[N^{1/4-\eta},N^{1/4+\eta}]$ for every fixed $\eta>0$. If one side is supported outside those two bands, the squared error is $O_\eta(N^{19/8-\delta(\eta)})$ with some $\delta(\eta)>0$. The two lists are fixed across targets subject to Note 82r1's stated activity and complexity rules. This covers both signs and disjoint boxes; no matching lower bound inside the bands is asserted.
* **Corollary 3.** The positive semiprime model of [Note 80](../note-80/) needs only the fourth-root band with coefficient $3/4$ and its precise center. The ordinary and two-product discrepancies are compared with a minus sign. Comparing the ordinary discrepancy and the mixed one-prime/one-product discrepancy uses a plus sign. The equivalence of fixed-power savings applies over the full interval or on the even targets there.
* No four-factor exclusion or strict whole-range improvement for the ordinary individual mean square is claimed. This is not a pointwise result or a resolution of B22.

## Inputs and comparison with earlier work

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present Goldbach comparison.
* [Z] The frozen proof cites T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang as in [Hexagon 2612.01454v1](https://hexagonmath.org/pdf/2612.01454v1); their [updated author list](https://github.com/czynb666/goldbach-19-8/commit/af617a84fae60f3c40e6e54e99ffe2a9232678f4) includes Zihan Wang as fourth author. The ordinary whole-range $19/8$ estimate, underlying bilinear lattice method, label exchange, graph lifts and path counts are theirs.
* At the [12 December 2026 pin](https://github.com/czynb666/goldbach-19-8/commit/a1e203b0e313cec3c4027392e8e6724ce1237891) of the same project, [C31 ROWPAIRS](https://github.com/czynb666/goldbach-19-8/blob/a1e203b0e313cec3c4027392e8e6724ce1237891/research/notes/codex/teams/C31/ROWPAIRS.md.txt) and [C34 ROW-INTERSECTION](https://github.com/czynb666/goldbach-19-8/blob/a1e203b0e313cec3c4027392e8e6724ce1237891/research/notes/codex/teams/C34/ROW-INTERSECTION.md.txt#L72-L177) already present five-group endpoint exclusions. In fact C34's single-graph argument suffices once our first graph has reached (23), including in the arbitrary short-weight application. See §5. These are research attachments, not a priority claim here.
* [C31 L5-R4 §8](https://github.com/czynb666/goldbach-19-8/blob/a1e203b0e313cec3c4027392e8e6724ce1237891/research/notes/codex/teams/C31/L5-R4.md.txt#L455-L527) already uses projection across lifting pairs and a full-interval character bound at another quantitative threshold. See also [C34 S6f](https://github.com/czynb666/goldbach-19-8/blob/a1e203b0e313cec3c4027392e8e6724ce1237891/research/notes/codex/teams/C34/S6f.md.txt) on $451/95$ in base $Q=\sqrt N$, and [C31 L4-R5](https://github.com/czynb666/goldbach-19-8/blob/a1e203b0e313cec3c4027392e8e6724ce1237891/research/notes/codex/teams/C31/L4-R5.md.txt) on split atoms. We do not claim to improve their five-group numerical threshold.
* The alternative proof here takes the projected rows back to the original observations through (27)–(29), forcing a second, integer family of dilations. The mixed graph retains a residue coordinate for noncoprime fixed labels. See also [Note 81](../note-81/) on a two-prime-family graph, [Note 83](../note-83/) on the integer collision count and [Note 84](../note-84/) on the path estimates.

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. Revision 1 passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_fifth_boundary.py
pdflatex -no-shell-escape -halt-on-error FifthBoundary.tex
pdflatex -no-shell-escape -halt-on-error FifthBoundary.tex
~~~

The standard-library script checks the graph exponents and equality on a finite grid, the inverse kernel budgets, and projected rational fibers in the residue lift. These finite checks do not prove the analytic estimates. PDF files may vary with TeX distribution and build date.
