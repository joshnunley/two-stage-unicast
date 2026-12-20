# Routing is optimal for two-stage multiple unicast

Joshua Nunley · Companion to v0.2.0

[Proof map and replay](VERIFY.md) · [AI contributions](AI_USE.md)

Run `python3 verify.py all` here with Python 3.12, Bash, Git, elan and the pinned toolchain installed. The first online run uses Lake to prepare Mathlib. See the guide for local dependency caches. There is no external numerical premise.

The guarantees concern two simultaneous transmission rounds with fixed alphabets and no outside side information. Exact recovery yields a fractional path plan for all messages, within each directed link's budget. On a fraction ρ of successes, one plan loses at most −log ρ nats in total at every sender and every receiver. This constant is attained even for arbitrarily many pairs. The exponent bound concerns joint recovery on independent uniform inputs.

The proofs of the channel-law assertions, the exact common-endpoint exponent and the information-routing theorem require the paper. The formal parts of the noisy extensions and all remaining written arguments are distinguished in the guide. The original public version remains available at [v0.1.0](https://github.com/joshnunley/two-stage-unicast/tree/v0.1.0).
