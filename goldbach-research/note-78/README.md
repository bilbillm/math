# 立方根边界上的差值能量 / The complete contrast at the cube-root boundary

[一页中文导读](BoundaryEnergy-Guide-CN.pdf) · [English paper](BoundaryEnergy.pdf) · [TeX](BoundaryEnergy.tex) · [Frozen proof](BoundaryEnergy-78.md)

对同一批偶数，用双 Vaughan 权算出 $V$，用双冯·曼戈尔特权算出 $S$，再把两种分数之差逐个平方后相加。这次求准了整个平方和的对数指数：它是 **31**。把 $S$ 换成混合权 $M$，两个平方和之比趋于 1。

第 77 稿算出高峰部分的对数指数是 **28**。这两项的主幂都是 $N^{7/3}$，但高峰仅占完整差值能量的 $(\log N)^{-3+o(1)}$。主要贡献来自分母刚越过原立方根界线的那一段。

## Exact scope

Use the complete separated sequences (1) without extra label filters. For $\lVert X\rVert^2$ the **sum**, not the mean, of $|X(n)|^2$ over even $n$ in $[N,2N]$, write $D=\lVert V-S\rVert^2$. Then

$$D=N^{7/3}(\log N)^{31+o(1)},\qquad \lVert V-M\rVert^2\sim D,\qquad \lVert V\rVert^2\sim D+\lVert S\rVert^2.$$

The upper and lower estimates of $D$ differ at most by powers of $1+\log(1+\log N)$. There is no leading constant here. The last equivalent is **relative to the sum** on the right; its error need not be $o(D)$ if $\lVert S\rVert^2$ is much larger. Thus it gives a stronger lower bound for $V$ alone, not a matching upper bound. For each of $Z=V-S,V-M$ the high-set fraction above uses $|\widehat Z|>cN^{3/2+\eta}$ with $c>0$ and $0<\eta<35/1536$ fixed. No pointwise estimate solving B22 or ordinary Goldbach is claimed.

## Inputs and comparisons

* **[D]** OpenAI, [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), primitive Dirichlet critical-line theorem `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` in [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/index.html) at the same pinned commit. We did not rebuild this external input. That verification does not cover the present B22 argument.
* [Note 69](../note-69/) supplies the centered convolution, [Note 70](../note-70/) the common transfer and earlier power upper bound. [Note 72](../note-72/) and [Note 73](../note-73/) supply variation and discrepancy estimates, [Note 74](../note-74/) already matches the contrast power, and [Note 77](../note-77/) treats the high Fourier values. New steps include the shifted discrete resonance estimate, a third large prime in the boundary construction, and a projection of the centered convolution. See §10 for frozen hashes.
* Granville, Koukoulopoulos and Maynard study [moments of partially smoothed Möbius divisor sums](https://arxiv.org/abs/1606.06781). Lartaux studies a [two-divisor Hooley function with character weights](https://arxiv.org/abs/2102.06252). Related preprints include W. Aquila’s [one-divisor absolute moments](https://hexagonmath.org/2611.01098v1) and B. Pouly’s [local Vaughan cells with prescribed divisors](https://hexagonmath.org/2611.01195v1). Here both negative local assignments are Möbius assignments, with the moving strip from (1) removed.
* For the distinct ordinary Goldbach mean-square problem see T. Zhou, L. Zou, K. Yang, X. Miao and T. Yang, [Theorem 1.1](https://hexagonmath.org/pdf/2612.01454v1#page=1).

## Reproduction and status

The frozen English Markdown is the reviewed mathematical source. It passed two independent AI paper checks. This is not peer review or a Lean verification of the analytic proof, and this archive does not represent an official submission or score.

Run in this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 check_boundary_energy.py
pdflatex -no-shell-escape -halt-on-error BoundaryEnergy.tex
pdflatex -no-shell-escape -halt-on-error BoundaryEnergy.tex
~~~

The standard-library script tests parity folding, exact complete-period Ramanujan orthogonality, shifted four-slot coefficients and exponent arithmetic, not the analytic estimates. The PDF may vary with the TeX distribution or build date.
