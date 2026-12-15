# The even orders of a box relaxation: an exact formula and two exceptions

[Manuscript (PDF)](EvenClassification.pdf) · [LaTeX source](EvenClassification.tex) · [Archive index](../README.md)

Problem 6 formula holds at N=2 and every even N≥8, but is strictly below the true shift at N=4 and 6. Exact optima at those two orders are not claimed.

Paper proof plus exact arithmetic replay.

AI assistance: OpenAI AI systems contributed to the drafting, mathematics, and internal checks. This is a research manuscript, not independent journal peer review. The PDF and LaTeX match the frozen manuscript; the reproduction files do not extend its claims.

## Reproduction

With 64-bit CPython 3.12, run:

~~~bash
python3.12 -m venv .venv
.venv/bin/python -I -m pip --isolated install --require-hashes --only-binary=:all: --no-deps --disable-pip-version-check --index-url https://pypi.org/simple -r requirements.lock
.venv/bin/python -I -B verify.py
~~~

The lock lists NumPy 2.3.5 and python-flint 0.9.0 wheels. Installation requires network access. Verification is offline and uses exact arithmetic, not an SDP solver. The deterministic arithmetic transcripts are included for comparison.

Companion manuscripts: [9](../09-bk-corner-limits/), [11](../11-odd-classification/).
