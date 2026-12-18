# Routing is optimal for two-stage multiple unicast

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

[Paper (PDF)](paper/paper.pdf) · [Readable text](paper/paper.md) · [Verification](VERIFY.md) · [Results](metadata/results.json) · [Citation](CITATION.cff)

**Can coding beat fractional routing in two simultaneous transmission stages?** No. If every input is decoded correctly, there is a fractional routing with the same budget on every link in every stage. This holds even with nonlinear operations and multiple messages per sender and receiver.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, writing, implementation and review. See [AI_USE.md](AI_USE.md). Independent human verification is outstanding.

## The results

Each source has a row of independent messages. Each sink wants its column. Sources transmit to relays, then relays transmit to sinks. The schedule and local functions are fixed in advance. Each source knows its own inputs. Receivers have no other side information. Alphabet sizes can differ from link to link.

* [Exact routing](lean/Main.lean). If every input is decoded correctly, a nonnegative real flow through these relays meets every demand within each link budget. Sizes are logarithms of alphabet cardinalities.
* [Sharp finite bound](lean/Sharp.lean). If a code succeeds jointly on a fraction $p>0$ of all inputs, the demands admit a single fractional routing after dropping at most $\log_2(1/p)$ bits in total per sender and per receiver. The coefficient one is sharp. The paper gives a parity example.
* [Counting bound](lean/Probability.lean). A violated integer price inequality gives an explicit upper bound on the probability of delivering the entire array on independent uniform inputs.
* [Strong converse](lean/Converse.lean). Fix the finite layers, rates and capacities. If fractional routing is impossible, some $c>0$ bounds joint success by $e^{-cn}$ for every block length $n$. The same constant works across all codes meeting those rate and capacity requirements.

Sections 10–12 of the [paper](paper/paper.md) give separate arguments for independent noisy links. They give a quantitative converse in terms of relative entropy and routing loss, exact in the exponent for a common source or a common sink. They also route the information recovered about each message using the actual mutual information across each channel, and derive an exponential converse for blocks of independent memoryless channels. These extensions are outside Lean.

For a fixed schedule on an undirected graph, take three copies of each vertex and add storage links between consecutive copies. Projecting the resulting flow back preserves the total shared budget. This application is explained in Section 4 of the paper.

## The idea

Give each demand and each link an integer price. A demand's price cannot exceed the sum of the prices on any path that could serve it. Record that many copies of each transmission. By reading the copies of each requested message in reverse order, every relay output that was left out can be computed from source transmissions that were kept. This gives an injection and proves every price inequality for fractional routing. For codes that make errors we apply the injection to tables on which every combination of source rows succeeds. For the sharp bound we instead measure the dependence created by conditioning on successful recovery. Section 8 proves an entropy inequality that also handles noisy observations.

See [the reindexing proof](lean/Reindex.lean) and [a nonlinear example](scripts/examples.py). The [rebuild guide](VERIFY.md) covers all 29 local Lean modules and 135 axiom reports.

## Scope and prior work

The motivating [two-stage question](https://github.com/breadslightlystale/network-coding-gap/blob/5be5d504f8141327187381a30e135dbffcb29e7e/Network.tex#L279) appears in the [AI research draft Network v0.1](https://github.com/breadslightlystale/network-coding-gap/releases/tag/v0.1). The exact theorem rules out the proposed growth at depth two. No claim in the draft is needed here. [Kosut and Kliewer](https://arxiv.org/abs/1706.08172) study strong converses and edge removal in network information theory.

For directed networks the threshold is sharp. The [classic example of Harvey, Kleinberg and Lehman](https://www.cs.ubc.ca/~nickhar/papers/Gaps/TR964.pdf#page=4) permits arbitrarily large advantages in three stages. With **more stages**, coding can beat routing even on undirected graphs, as shown by [Braverman and He](https://arxiv.org/pdf/2610.10108#page=2) and [Zhang, Li and Li](https://arxiv.org/pdf/2610.09367). Two stages refers to the dependencies of the schedule. A network with short paths can run a much deeper code. The theorem makes no integrality claim for a single use.

No claim of priority is made. Please cite the [versioned preprint](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/paper/paper.pdf) and identify the tag or commit used.
