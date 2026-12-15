# Quartic limits on products of simplices

[English paper (PDF)](ProductSimplexLimits.pdf) · [LaTeX](ProductSimplexLimits.tex) · [中文导读](ProductSimplexGuide.pdf) · [Archive index](../README.md)

The paper proves an exact quartic limit for the ordinary Putinar shift on every fixed Cartesian product of standard simplices, for bounded semialgebraic families of bounded degree. It uses individual barycentric generators and one total-degree cap across all blocks. The frequency body is the unit ball of the sum of the block Euclidean norms. The paper also gives a criterion for a vanishing limit, when the rate improves by a positive power, and an additive-degree perturbation absorption lemma. Arbitrary positive constants are characterized variationally, not evaluated. This is not a result for every polytope or for a different generator presentation.

OpenAI AI systems contributed to the proof, drafting and separate internal mathematical checks. Two internal proof checks completed. This is a paper proof, not Lean validation or external peer review. The small Python check below covers only sample identities and earlier normalization examples.

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B check_examples.py
~~~

Build the TeX files twice with XeLaTeX, shell escape disabled, and a fresh build directory. The Chinese guide uses Noto CJK SC.
