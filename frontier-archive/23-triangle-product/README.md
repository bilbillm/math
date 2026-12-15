# A three-corner obstruction for the triangle product

[English paper (PDF)](TriangleCubic.pdf) · [LaTeX](TriangleCubic.tex) · [中文导读](TriangleCubicGuide.pdf) · [Archive index](../README.md)

On the triangle $x,y,z\ge0$, $x+y+z=1$, use the ordinary quadratic module with individual generators $x,y,z$. The minimal shifts to certify $xyz$ at whole degrees 3 and 5 are exactly $1/48$ and $1/2160$. For every odd $n\ge7$ the shift is strictly above $1/[16n(n-2)^3]$ and at most $1/[16(n-3)^2(n-2)(n-4)]$. The next even order has the same shift. These bounds give $n^4E_n\to1/16$ but not an exact general finite shift or second coefficient. This is the two-dimensional triangle with one dependent barycentric coordinate, not the solid tetrahedron.

The lower bound uses the one-corner spectral interpolation of [No. 22](../22-radial-root-criterion/) and a compatibility test at the centroid. The upper bound uses the exact two-coordinate certificate from [No. 13](../13-simplex-five-squares/). Goel's earlier weighted slice and degree lower bound are credited in the paper.

OpenAI AI systems contributed to the mathematics, draft, and separate internal mathematical checks. This is a paper proof, not a Lean formalization or external peer review. To verify the example calculations and both low-order polynomial identities using the Python 3 standard library:

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B check_examples.py
~~~

The all-orders argument is the paper proof, not the script. Compile the TeX files twice with XeLaTeX, shell escape disabled, in a separate build directory. For the guide install Noto CJK SC. Font and engine versions can change the PDF bytes.
