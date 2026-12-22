# How to check the two-stage theorem

The five theorems of the paper are proved in Lean, together with the finite reduction, the applications and the examples in the text.

| In the paper | Lean declaration |
|---|---|
| Theorem 1 | [two_stage_routing](lean/Main.lean) |
| Theorem 2 | [strong_converse](lean/Converse.lean) |
| Theorem 3 | [sharp](lean/Sharp.lean), [minimum_loss](lean/Loss.lean), [endpoint and endpoint_block](lean/Endpoint.lean) |
| Theorem 4 | [exponent_attained and noisy_exponent](lean/Exponent.lean) |
| Positive exponent outside the region at the Shannon capacities | [exponent_pos and noisy_strong_converse](lean/Exponent.lean) |
| Exact exponent for one source or one sink | [exact_exponent_source, exact_exponent_sink, exact_exponent_bits](lean/Exact.lean) |
| Inequality (10) | [parallel_code](lean/Reduction.lean) |
| Theorem 5 | [information_routing, estimate_routing, noiseless_routing](lean/Gain.lean) |
| Second proof of decay | [second_decay](lean/Decay.lean) |
| Two rounds on one graph, directed and undirected | [schedule_routing and undirected_routing](lean/Schedule.lean) |
| Limiting rate region | [achievable_iff](lean/Rates.lean) |

No statement assumes an entropy inequality, a coding theorem or an external calculation. The examples exercise the model independently. Neither their output nor the logs enter the Lean proof. What stays outside Lean is listed in Section 7.

## Replay

From this verification directory run

~~~sh
python3 verify.py all
~~~

Use Python 3.12 with the standard library, Bash, Git, standard Unix utilities including grep, sed, diff and mktemp, and elan. The [toolchain](lean-toolchain) selects Lean 4.33.1 and [the manifest](lake-manifest.json) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and eight transitive packages. The first online run uses `lake exe cache get`. Alternatively set `MATHLIB_PACKAGES` to an absolute path containing the nine Git checkouts with compiled dependencies in each package's `.lake/build/lib/lean`. The wrapper reads their HEADs. Use clean, trusted binaries and an unmodified compiler. Commit checks alone cannot verify the binaries. The optional `LEAN_BINARY_MIRROR` is a colon-separated search path for a verified copy of those same package binaries on fast storage. Leave it unset for a normal build. A prebuilt directory must contain every imported module, including the ZMod modules.

| Command after `python3 verify.py` | Work performed |
|---|---|
| `all` | Check input hashes, check dependency revisions, rebuild all local Lean modules, read each axiom report, run both diagnostic programs, recheck inputs |
| `lean` | Same fresh Lean build without examples |
| `examples` | Recompute the independent examples and rejection tests only |
| `records` | Inspect the stored source, guide and log hashes and check the archived report inventory only |

The reference replay on Indiana University Big Red 200 used Python 3.12.11 and a node-local copy of the compiler and dependencies. [The transcript](evidence/replay.log) lists the commits, module order, axiom reports and program results. [check.sh](lean/check.sh) builds in a fresh temporary directory, makes warnings fatal, rejects placeholder constructs, detects an omitted local module and checks `#print axioms` outputs in source order. The expected total is **62 modules and 341 reports**. A report may use only `propext`, `Classical.choice` and `Quot.sound` or no axioms. This is a check of the named declarations and their dependencies. The source filter by itself proves nothing. `lake build` alone does not perform this audit. The SHA-256 lists detect drift relative to this package. They are not digital signatures.

## 1. Read the model before reading the bounds

All names below are in `TwoStage` unless prefixed otherwise. The types are finite where counting and optimization require finiteness. A row ranges over the full product of its entries. There is no field assumption.

| In the paper | Formal meaning |
|---|---|
| Finite sources, relays and sinks | Types `S R T`, with `Nonempty R` in Theorems 1 and 2. A dummy relay with singleton link alphabets suffices if needed. |
| Message cells and two link alphabets | `X s t`, `A s r` and `B r t` are arbitrary nonempty finite types. Missing entries use a singleton. [size](lean/Counting.lean) is the natural log of the cardinality, so sizes are in nats. |
| Deterministic two-stage code | [Attempt](lean/Layers.lean) gives the three local functions. The first sees its own row, the second the tuple arriving at its relay, the decoder the tuple at its sink. `Code.correct` requires every column on every input. |
| Joint success | [works](lean/Padding.lean) requires all sinks to succeed on the same input. [success](lean/Probability.lean) divides the number of these inputs by the size of the full product. Probabilistically this is the independent uniform law. |
| Path flow | [Routing](lean/Routes.lean) is nonnegative, sums exactly to the demand over relays, sums over sinks at the first link and over sources at the second. This is fractional routing with separate directed budgets. |
| Endpoint losses | [PartialRouting](lean/Augment.lean) has one array `lost` between zero and `x`, both sets of sum constraints at once, and a plan for `x - lost`. [Feasible](lean/Loss.lean) also requires the scalar budget to be nonnegative, including when both endpoint types are empty. |

## 2. Follow one copy

In equations (1)–(2), [Prices](lean/Layers.lean) uses nonnegative integers and checks every triple, including paths with missing links. The index order in the inequality is `s r t`. `natCost d x` is the sum of products over source and sink after casting the integer prices to reals. [Test](lean/Scaling.lean) is the corresponding family over nonnegative real prices.

Each demand copy `i` is zero based with `0 ≤ i < d`. For `d=5, p=2, q=3` read `j=0,1,2` from the second record and `j=3,4` from first-record indices `1,0`. With `j≥q` and `j<d`, the inequality `d≤p+q` gives `d−1−j<p`. For an inactive row use padding. A single sink can align different rows at different sources. [recover, readBack, inject](lean/Reindex.lean) reconstruct the observation and its requested entries. [count](lean/Counting.lean) takes log cardinalities. No measure on the inputs is needed here.

[rounded_prices, down, up, integral_to_real](lean/Scaling.lean) preserve the path inequality on rounding up, bound the loss in the link side by the sum of capacities, and eliminate a positive real violation by scaling. [route](lean/Duality.lean) separates the compact convex load set from the lower orthant, using [coordinate prices](lean/LinkPrices.lean) and [the cheapest relay](lean/Cheapest.lean). [Routing.test](lean/Loss.lean) proves necessity. [two_stage_routing](lean/Main.lean) finishes Theorem 1.

## 3. Count successes and quantify the gap

For (4), [Rectangles.step and density](lean/Rectangles.lean) expand one independent source at a time using [mean_pow](lean/Averages.lean). The lists have length `m≥1` and allow repetitions. For (3), `m>d s t` for each cell. There is no upper bound on the link prices in this noiseless construction. [store_injective](lean/Padding.lean) uses the spare row at `m−1`, repeats that row for longer records, and stores the unused entries. [success_bound](lean/Probability.lean) has exponent `(p·a+q·b−d·x)/m^|S|`, also for zero success.

[strong_converse](lean/Converse.lean) picks the strict integer test, then `m=1+Σ d` and a positive constant before quantifying over the scale, all alphabet families and every attempt. The message sizes are **at least** the scaled target rates. Both link-size arrays are **at most** the scaled capacities. The real scale includes all positive integer block lengths.

## 4. Check the simultaneous conclusion

[Information.Diagram](lean/Diagram.lean) models observations as partitions of a finite sample space. Finer partitions carry more information. The class [Law](lean/Fibers.lean) gives the sample space an arbitrary finite probability law, zero masses included. `joint` combines observations and `given` is conditional entropy. For the entropy lemma, [First and Second](lean/Noise.lean) separately bound conditional noise and total output entropy and impose nonnegative budgets. The second allowance is called `n` in some Lean modules and ℓ in the paper. It is unrelated to block length.

* [Entropy](lean/Entropy.lean), [Joint](lean/Joint.lean) and [Correlation](lean/Correlation.lean) supply the chain, conditioning and total-correlation inequalities. [source_layer](lean/SourceLayers.lean) proves (8). [high and sink_layer](lean/SinkLayers.lean) distinguish `j≥v t` from the low indices charged to total correlation. The reversal is at `d−1−j`. Source charges run below `u s + Σ v` and sink charges below `Σ u + v t`.
* [split_gap and inequality](lean/Balance.lean) give (6) with total correlation plus the row deficits and sink penalties. [extra_relay and discard](lean/Augment.lean) use `Option R` to represent one additional relay. [joint_routing](lean/JointGap.lean) gives (7) with the larger loss budget, for every finite law.
* [gap_success](lean/SuccessSet.lean) evaluates the gap on the uniform nonempty success set. [sharp](lean/Sharp.lean) gives the single plan at `−log(success)`. `sharp_bound` accepts any lower bound on feasible loss. [minimum_loss and loss_zero_iff](lean/Loss.lean) prove attainment and the zero criterion using closed price inequalities. [endpoint, scale_lower, loss_scale, endpoint_block](lean/Endpoint.lean) give (5), the scaling comparison, exact positive homogeneity and the explicit block exponent. They handle zero success before taking logs.
* [loss_change, loss_mono and continuous_loss](lean/Lipschitz.lean) bound the change of the loss by the sum of the absolute changes of demands and budgets. [loss_distance](lean/Distance.lean) identifies the loss with the least distance to a routable demand array in the norm `endpointNorm`, the larger of the greatest absolute row sum and column sum. `coordinatewise` is the form used in the comparison with Kosut and Kliewer.
* [Parity.forced and Parity.sharpness](lean/Parity.lean) work for every finite nonempty index type. The diagonal holds a bit, and on a requested path either the first or second link is a singleton. Every diagonal loss equals log 2. The two parity choices cover all inputs, and each has success at most one half by (5). Thus the even guess attains equality. [repeat_success and Parity.sharpness_block](lean/Repeat.lean) give equality at every positive block length. [cover, advice, random_bound](lean/Advice.lean) give the finite advice and independent finite mixture statements for a common alphabet family.
* [round_budget](lean/Rounding.lean) applies to a plan, a nonnegative scale and a positive unit cost. Taking the cost to be log 2 gives the two link inequalities and loss strictly below the relay count in bits per pair. [rounded_code](lean/Rates.lean) builds the code that sends these bit strings along their paths. `Achievable` says that the rates are limits of the rates of codes within the budgets at every block length with success tending to one. `achievable_iff` equates this with the existence of a routing.

## 5. Noisy links

**Model.** [NoisyCode, Links and weight](lean/Noisy.lean) define the code, the transition probabilities and the probability of an outcome, a triple of messages, first outputs and second outputs. `reliability` sums the weights of the outcomes on which every sink succeeds, for independent messages with laws `μ`. `noisySuccess` takes the messages uniform. [Links.power](lean/Block.lean) is the block of `n` independent uses with the whole input block chosen at once.

**Theorem 4.** [IsLaw, Supported, info and kl](lean/Channel.lean) define joint laws of one channel use, mutual information and divergence from the channel driven by the input marginal. `info_eq` and `kl_eq` give the usual formulas. `Allowed` collects one supported joint law per link, and `objective` is the bracket in (9). [Conditioned](lean/Conditioned.lean) puts the law of the experiment given success on the set of successful outcomes. [Letters](lean/Letters.lean) defines the law of a uniformly chosen letter of the block and proves the two entropy bounds and the likelihood formula without assuming independence after conditioning. [conditioned_bound](lean/Block.lean) proves the identity `−log ρ = G + n Σ D` through the hypothesis structure `Conditioned` of [ChannelBound](lean/ChannelBound.lean), which is now a proved intermediate statement. [compact_allowed, continuous_objective, exponent_attained, noisy_exponent](lean/Exponent.lean) finish the theorem. `capacity` is the supremum of the mutual information over input laws. `noisy_strong_converse` chooses its constant before the block length, message sets and code.

**One source or one sink.** The proof here replaces the cited exponent of Dueck and Körner and the random label permutations. [greedy](lean/Greedy.lean) picks codewords one after another, and [link_code](lean/Coding.lean) concludes that for any supported joint law `Q` and `ε>0` all long enough blocks carry any message set of size at most `exp(n(I−ε))` with success at least `exp(−n(D+ε))` **for every message**. [routed_success](lean/Achieve.lean) multiplies these bounds along the paths. [exact_exponent](lean/Exact.lean) allows message sets of any sizes whose rates converge to `r`. The binary strings of the paper are `exact_exponent_bits`. `best` is the largest success over all codes.

**Inequality (10).** [density_with](lean/Mean.lean) is the product inequality (4) for arbitrary independent laws with shared side randomness. [Seeded.Network](lean/Seeded.lean) separates channel inputs, outputs and seeds, with `last=m−1`. `simulate` identifies each read with a particular seed and row choice and `recover` reconstructs the data on a good table. In [Reduction](lean/Reduction.lean) a seed is a function from the inputs of a link to its outputs, drawn from the product of the transition laws. `good_probability` bounds the probability of a good table below by the stated power of the success probability. `parallel_code` fixes the shared rows and spare seeds by averaging and returns a code with one sender and one decoder. `parallelSuccess` runs that code over the actual channels.

**Theorem 5.** [Experiment.Independent](lean/Informed.lean) states independence of the message rows and of the channels through entropies. `Independent.price` proves the price inequality for one use of the network, with the layer counting of Sections 8 and 9 in place of the parallel copies. [information_routing](lean/Gain.lean) holds for every order of the messages, given by an injective rank `ρ`. It needs independent rows. Messages at the same source may depend on each other. Correct decoding is not assumed. `gain` is `I(W_i;O_t∣W_{<i})`, written as a difference of conditional entropies. `firstShare` and `secondShare` are the mutual informations of the links in the actual experiment. `estimate_routing` needs all messages independent.

**Second proof of decay.** [capacity_output](lean/Arimoto.lean) shows that the output law attaining the capacity is positive wherever an input can lead and that every transition law has divergence at most the capacity from it. `arimoto` is the converse for equally likely messages and one tilt. [second_decay](lean/Decay.lean) gives the exponent `n η Δ/(2 m^(|S|+b))` with `η=t/(1+t)`, where `t=α−1` depends on the channels, prices and `Δ` only.

## 6. Graphs and examples

[Rounds and Schedule](lean/Schedule.lean) describe two rounds of transmissions on a finite vertex set. `ends` gives the sender and the recipient of each transmission. A vertex keeps its messages and everything it receives. `schedule_routing` returns path flows in which every unit of demand uses a transmission or waits in each round. `undirected_routing` adds both directions and both rounds into one budget per edge.

[ThreeStage.xor](lean/ThreeStage.lean) is the three-stage code with one bit per pair, and `coding_gap` bounds the routable fraction by one over the number of pairs. [Cuts](lean/Cuts.lean) checks all 128 cuts of the example in Section 2, shows that no routing or exact code exists, and checks the two-source example of Section 13.

## 7. What is not in Lean

The comparisons with other papers, including what those papers prove, are statements in the text. So are the remarks about units, erasing cycles and the interpretation of a finite block without feedback as a use of a physical network. The question in the Network v0.1 draft is quoted from that draft.

## 8. Diagnostics

[examples.py](scripts/examples.py) tests 512 reverse reconstructions for a nonlinear binary code, all 128 cuts of the seven-vertex example, 256 success sets with 64 tables each and 16 decoders. Its independent noisy test enumerates 262,144 tables. It checks success on every good table and compares the full marginal law of each of two reads with a direct single-run experiment. Only the four nonconstant seeds are needed in that example. The rectangle test uses the six independent variables, with list length three.

[diagnostics.py](scripts/diagnostics.py) prints the five-copy example, checks parity on all words for two through nine pairs and checks the Section 10 identity on a deliberately nonuniform conditional experiment. A fair bit is repeated twice, two independent binary symmetric links flip with probabilities 1/3 and 1/4 per use, the relay forwards and the sink takes AND. There are 168 successful elementary outcomes out of 288. For each link the counts pooled over two coordinates sum to 336. For conditional pair count `c` and input count `a` the conditional probability is `c/a`. Instead of evaluating logarithms, the program multiplies `(a/c)^c` and `((c/a)/W)^c` over positive counts, accounting for both coordinates. With `m=168` the accumulated products check `ρ^(−m)=exp(mG) exp(2mΣD)` exactly as rational numbers. The program rejects negative and uncovered prices, a negative empty budget, sender, receiver and cell violations, and missing or sign-reversed divergence.
