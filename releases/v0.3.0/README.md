# Routing is optimal for two-stage multiple unicast

Joshua Nunley · v0.3.0

[Paper](paper/main.pdf) · [Self-contained source](paper/main.tex) · [Verification guide](verification/VERIFY.md) · [Contributions](verification/AI_USE.md)

All five theorems are now proved in Lean, together with the finite reduction for noisy links, the second proof of decay, schedules on one graph, the limiting rates and the examples. The result for one source or one sink now allows any message sets with limiting rates. The information routing theorem needs independence only between the messages of different sources. Both have new proofs. Statements about other papers are not formalized. There is no external calculation in the Lean premises.

For the PDF, run pdfLaTeX twice on main.tex inside the paper directory. For a full verification, enter the verification directory and run `python3 verify.py all`. The files at the repository root describe the original v0.1.0 and have been retained unchanged.
