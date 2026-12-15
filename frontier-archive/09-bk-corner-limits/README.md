# Sharp corner constants for two sum-of-squares hierarchies on the square

[Manuscript (PDF)](BKCornerLimits.pdf) · [LaTeX source](BKCornerLimits.tex) · [Archive index](../README.md)

Computes the leading constants (√2−1)⁴ and 4(√2−1)⁴ for Baldi–Kočvara Problems 5 and 6. See the attached correction to §5. Finite orders are treated by 10–12.

Paper proof plus independent exact algebra checkers.

AI assistance: OpenAI AI systems contributed to the drafting, mathematics, and internal checks. This is a research manuscript, not independent journal peer review. The PDF and LaTeX match the frozen manuscript; the reproduction files do not extend its claims.

> **Correction to §5 (read first):** [Correction to the even-order axis comparison](EvenAxisCorrection.pdf) ([source](EvenAxisCorrection.tex)). The theorem statements are unchanged. [Manuscript 10](../10-even-classification/) incorporates the correction.

## Reproduction

Run: `python3 -I -B replay.py` with Python 3.10 or later (standard library). To also run the independent implementation with SymPy 1.14.0 installed, run `python3 -B replay.py --sympy`. The log files are deterministic checker outputs. [Prior-work comparison](PRIOR-ART.md).

Companion manuscripts: [10](../10-even-classification/), [11](../11-odd-classification/), [12](../12-linear-square/).
