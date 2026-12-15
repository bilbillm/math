# Hard-edge universality at simple corners

[English paper (PDF)](HardEdgeCorners.pdf) · [LaTeX](HardEdgeCorners.tex) · [中文导读](HardEdgeGuide.pdf) · [Archive index](../README.md)

The exact local polynomial kernel at any fixed simple vertex of a convex polytope scales at distance n⁻² and has a coupled Bessel limit. This also covers convex orthant corners containing a relative box, with arbitrary real Jacobi powers greater than −1. The complete kernel only depends on the polar of the square-root lift, equivalently on the downward closure of the original body in its corner coordinates. The manuscript also proves a nonconvex star-body centre transfer. It does not cover all nonconvex interior or boundary points, or nonsimple vertices.

Both main proofs were separately checked twice by AI-assisted internal mathematical review. This is a paper proof, not Lean validation or journal peer review. The optional standard-library checker covers exact normalization examples, not the theorem.

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B check_examples.py
~~~

Build both TeX files twice in a separate directory using XeLaTeX with shell escape disabled. The Chinese guide uses Noto CJK SC.
