# Routing is optimal for two-stage multiple unicast

Joshua Nunley · Lean development for v0.3.0

[Proof map and replay](VERIFY.md) · [AI contributions](AI_USE.md)

Run `python3 verify.py all` here with Python 3.12, Bash, Git, elan and the pinned toolchain installed. The first online run uses Lake to prepare Mathlib. See the guide for local dependency caches. There is no external numerical premise.

The guarantees concern two simultaneous transmission rounds with fixed alphabets and no outside side information. Exact recovery yields a fractional path plan for all messages, within each directed link's budget. On a fraction ρ of successes, one plan loses at most −log ρ nats in total at every sender and every receiver. This constant is attained even for arbitrarily many pairs. The exponent bound concerns joint recovery on independent uniform inputs.

All five theorems of the paper are now proved in Lean. The additions are the exponent for noisy links with its attained minimum, the exact exponent for one source or one sink, the reduction to one sender and one decoder, information routing, the second proof of decay, schedules on one graph, the limiting rate region and the examples. The guide maps each statement to its declaration and lists what stays outside Lean. The paper at [v0.2.0](https://github.com/joshnunley/two-stage-unicast/tree/v0.2.0/releases/v0.2.0) predates these additions and describes several of them as written arguments only.
