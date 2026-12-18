# Contributions and use of AI

**Routing is optimal for two-stage multiple unicast**

Joshua Nunley · Research preprint · Version 0.1.0

Joshua Nunley directed the research program, prioritized complexity questions with established community interest, requested Lean verification and a fresh review, and authorized public release. OpenAI Codex contributed substantially to this work. The research for this release used GPT-6.

## Mathematical work

The [two-stage question](https://github.com/breadslightlystale/network-coding-gap/blob/5be5d504f8141327187381a30e135dbffcb29e7e/Network.tex#L279) came from a separate AI research draft, [Network v0.1](https://github.com/breadslightlystale/network-coding-gap/releases/tag/v0.1), located during a literature review of another network coding result. No mathematical claim from that draft is assumed. The product density inequality is standard. The [paper](paper/paper.md) includes a proof and references.

Codex developed the reindexing and counting argument, the entropy argument, strong converses and the Lean development. It wrote the manuscript and examples and adapted the verification and typesetting scripts from the author's earlier projects. The main results were checked by Lean. The physical schedule interpretation, rounding to bit rates, randomized-code observation and additional noisy-channel results are arguments in the paper.

## Review record for v0.1.0

A separate fresh-context Codex reviewer examined the initial 14 Lean modules and the proofs of the two main theorems. The reviewer checked the earlier literature, definition of the two stages, quantifiers, reindexing, good tables, price duality and saved axiom reports. The reviewer reproduced the initial examples, checked 128 cuts in the added example and independently tested small codes, tables and price inequalities. The reviewer did not rerun Lean.

The review led to a more precise statement of the exact recovery hypothesis, additional literature comparisons and the example separating the price tests from individual cuts. The reviewer suggested the entropy comparison and its ordered conditional form, checked the proposed noisy-channel reduction and identified the role of shared spare seeds. This follow-up concerned the arguments, before the final text of Sections 11–12. The lead Codex session wrote and ran the noisy-channel example separately. The reviewer subsequently checked the sharp loss argument, inspected the entropy formalization, checked the noisy exponent argument and suggested the explicit use of permutations in achievability. The entropy development added 15 Lean modules. A separate Codex session assessed the results against earlier projects before release. Independent human verification and peer review are outstanding. No claim of priority is made.
