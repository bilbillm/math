# The odd orders of a box relaxation: exact certificates at every degree

[Manuscript (PDF)](OddClassification.pdf) · [LaTeX source](OddClassification.tex) · [Archive index](../README.md)

Problem 6 formula holds at every odd N≥3; closes the odd range, with a half-frequency certificate and all-order exact tail.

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

Companion manuscripts: [9](../09-bk-corner-limits/), [10](../10-even-classification/), [12](../12-linear-square/).
