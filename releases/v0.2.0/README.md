# Routing is optimal for two-stage multiple unicast

Joshua Nunley · v0.2.0

[Paper](paper/main.pdf) · [Self-contained source](paper/main.tex) · [Verification guide](verification/VERIFY.md) · [Contributions](verification/AI_USE.md)

This revision adds proofs of minimum loss, the block exponent, parity sharpness, advice, rounding estimates and selected steps of the noisy extensions. The guide identifies the arguments requiring the paper. There is no external calculation in the Lean premises.

For the PDF, run pdfLaTeX twice on main.tex inside the paper directory. For a full verification, enter the verification directory and run `python3 verify.py all`. The files at the repository root describe the original v0.1.0 and have been retained unchanged.
