# Routing is optimal for two-stage multiple unicast

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

**Abstract.** Suppose each source holds an independent message for each sink. Sources send to relays, then relays send to sinks. The schedule and finite alphabets are fixed in advance, and there is no extra side information. Every exact code, even a nonlinear one, admits fractional routing through the same relays within the same budget on each link. In particular two synchronous stages give no coding advantage on an undirected network. If a code succeeds jointly on a fraction $\rho>0$ of the inputs, one routing loses at most $\log(1/\rho)$ per sender and per receiver simultaneously. This is sharp. We prove the noiseless results in Lean by counting copies of the transmissions and by tracking entropy on the successful inputs.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, formalization, software, writing and review. Independent human review is outstanding. See [the contribution record](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/AI_USE.md).

## 1. What two stages permit

In multiple unicast each message has one intended recipient. A relay may combine the messages reaching it. A routing can only pass on parts of the original messages. Coding can help in general, including in undirected networks. How much interaction does that require?

**Theorem 1.** If a two-stage code is correct on every input, there is a fractional routing of the same messages through the same two stages. On every directed link in each stage the load is at most the logarithm of the size of its transmission alphabet, in the units used to measure the messages.

The issue arises when demands share endpoints. For a matching of sources to sinks the individual two-stage paths for distinct pairs share no link, so separate single-pair flow arguments suffice. Allowing many destinations per source and many sources per sink couples both layers.

**Theorem 2.** Fix the finite layers, nonnegative message rates and nonnegative link capacities. If these demands admit no fractional routing, there exists $c>0$ such that for every block length $n$ and every two-stage code at these rates,
$$
       \Pr[\text{all messages decoded correctly}]\le e^{-cn}
$$
on independent uniform messages. The constant is uniform over the alphabet choices and local operations. It may depend on the layers, rates and capacities.

The [question in Appendix A of Network v0.1](https://github.com/breadslightlystale/network-coding-gap/blob/5be5d504f8141327187381a30e135dbffcb29e7e/Network.tex#L279) asks whether two stages can give an advantage of order $\log M/\log\log M$ with $M$ endpoints. Theorem 1 gives an upper bound of one. That question appears in an AI-generated draft. Our derivation uses none of its claims. We make no priority claim.

## 2. Model and price inequalities

Let $S,R,T$ be finite sets of sources, relays and sinks, respectively, with $R$ nonempty. All alphabets are finite and nonempty. A missing link or a missing demand has a one-element alphabet. Multiple messages on the same ordered pair can be grouped in a product. Write
$$
 x_{st}=\log|X_{st}|,\qquad a_{sr}=\log|A_{sr}|,\qquad b_{rt}=\log|B_{rt}|.
$$
We use natural logarithms. Changing units scales all three arrays by the same factor.

### Codes and routings

The input is an arbitrary array $w$ with $w_{st}\in X_{st}$. A code consists of the following fixed functions.

* Source $s$ sends $F_{sr}(w_{s,*})\in A_{sr}$ to relay $r$.
* Relay $r$ sends $G_{rt}((F_{sr}(w_{s,*}))_{s\in S})\in B_{rt}$ to sink $t$.
* Sink $t$ applies $H_t$ to the tuple received from the relays. Its desired output is $(w_{st})_{s\in S}$.

An exact code always succeeds. A fractional routing assigns real amounts $u_{str}\ge0$ satisfying
$$
  \sum_r u_{str}=x_{st},\qquad
  \sum_t u_{str}\le a_{sr},\qquad
  \sum_s u_{str}\le b_{rt}.
$$
The two link inequalities are separate. The load of a zero-capacity link is therefore zero. A routing is a real-valued flow certificate. It need not send whole symbols in a single use.

### What it suffices to count

Choose nonnegative link prices $p_{sr},q_{rt}$ and nonnegative demand prices $d_{st}$ satisfying
$$
           d_{st}\le p_{sr}+q_{rt}\qquad\text{for every }s,r,t. \tag{1}
$$
Each unit sent along a path costs at least its demand price. Thus any fractional routing implies
$$
         \sum_{s,t}d_{st}x_{st}\le
           \sum_{s,r}p_{sr}a_{sr}+\sum_{r,t}q_{rt}b_{rt}. \tag{2}
$$
Write this as $d\cdot x\le p\cdot a+q\cdot b$. Section 4 proves that testing nonnegative integer prices suffices for the converse. The use of integer prices lets us turn each test into a counting problem.

### Why individual cuts are insufficient

Measure this example in bits. Take two sources $A,C$, three relays $1,2,3$ and sinks $a,b$. The unit links are $A\to1,2$, $C\to2,3$, $1\to a,b$, $2\to a$ and $3\to b$. Demand one unit each on $Aa,Ab,Ca$. For a source subset $P$ and sink subset $Q$ the minimum cut separating them sums, over relays, the smaller of the number of links from $P$ and the number into $Q$. This gives at least one for singleton pairs, two if just one subset has size two and the other one, and three for the full sets. All ordinary directed cut inequalities hold.

Give price one to $A\to1$, $2\to a$ and all absent links. Give the remaining links price zero. Set $d=1$ on each demand and zero on $Cb$. Every demanded path costs at least one. The available capacity has total price two against demand price three, so exact coding is impossible.

## 3. Recording the right copies

Fix integer prices as in (1). Take $d_{st}$ independent copies of $w_{st}$, indexed by $0\le i<d_{st}$. For each source $s$, assemble rows $W_s(i)$ by taking copy $i$ of each entry. Pad missing entries with fixed public symbols. Fix a public row $Z_s$ for every source.

**First record.** For link $sr$ store exactly the $p_{sr}$ symbols
$$
               F_{sr}(W_s(i)),\qquad 0\le i<p_{sr}.
$$

**Second record.** For every sink $t$ and index $j\ge0$ form a hypothetical input $V(t,j)$. At source $s$ use row $W_s(d_{st}-1-j)$ if $j<d_{st}$ and row $Z_s$ otherwise. For link $rt$ store the relay output to $t$ on input $V(t,j)$ for exactly $0\le j<q_{rt}$.

The hypothetical inputs can differ across sinks. We are constructing a mathematical record of a collection of inputs. We can evaluate the fixed maps as often as needed for this purpose.

**Reading backwards.** Fix $t,j$. A relay output to this sink is either in the second record or has $j\ge q_{rt}$. In the latter case each source with $j<d_{st}$ uses the row at index
$$
                0\le d_{st}-1-j < p_{sr}
$$
by (1). Its transmission to this relay is in the first record. Every other source uses a public row. We can therefore compute the missing relay output. All the recovered outputs to $t$ are for the same input $V(t,j)$, so applying $H_t$ gives the desired column.

**Example.** Take one path with $d=5$, $p=2$, $q=3$. As $j$ increases, the first three reads use stored relay outputs. The last two can use the stored source transmissions. For a different source the row index may differ at the same $j$.

For copy $i$ of entry $st$, take $j=d_{st}-1-i$. Its recovery proves that the two records together give an injection. Counting yields
$$
        \prod_{s,t}|X_{st}|^{d_{st}}
          \le \prod_{s,r}|A_{sr}|^{p_{sr}}\prod_{r,t}|B_{rt}|^{q_{rt}} .
$$
Taking logarithms proves (2). No alphabet operations or distributional assumptions were used.

## 4. From the inequalities to routing

### Sufficiency of the tests

Consider the set $K$ of pairs of load arrays obtained by splitting each $x_{st}$ arbitrarily among the relays, initially ignoring capacity constraints. It is a nonempty compact convex set, the linear image of a product of closed simplices. We seek an intersection with the coordinatewise lower orthant
$$
               L=\{(a',b'):a'\le a,\ b'\le b\}.
$$
If they are disjoint, strict separation gives a linear functional with its infimum on $K$ strictly above its supremum on $L$. All coefficients $p,q$ must be nonnegative since each coordinate in $L$ is unbounded below. The supremum is $p\cdot a+q\cdot b$. To minimize over $K$ send every demand through a cheapest relay, so the infimum is $d\cdot x$ for $d_{st}=\min_r (p_{sr}+q_{rt})$. This contradicts (2) for real prices.

For any real violation of (2), multiply all prices by a common positive integer $k$ and round each up. Inequality (1) survives because $\lceil u+v\rceil\le\lceil u\rceil+\lceil v\rceil$. The gap grows at least as $k$ times the original gap minus the sum of the link capacities. For large $k$ an integer violation remains. Section 3 rules this out, proving Theorem 1.

### A two-stage schedule on one graph

Take a fixed communication schedule with two simultaneous stages and arbitrary local memory. Make three copies of the vertex set. Place its first transmissions between the first and middle copies, and its second transmissions between the middle and last. Bundle parallel transmissions by ordered pair. For each vertex add a link to its next copy at each stage, large enough to transmit its entire local state. Only finitely many states are reached because the input is finite. These links represent storage. The construction also covers a vertex with several demands as sender and receiver.

Apply Theorem 1 and identify the copies, removing storage steps. The resulting fractional paths respect the actual directed budgets in each stage. A load through a bundle splits over its parallel links within their individual budgets. For rates in symbols per block position divide by the block length and by the log of the alphabet size. For an undirected link, adding those budgets across both directions and stages respects the original shared capacity. This gives the two-stage answer in Section 1. An arbitrary number of transmissions that depend successively on one another cannot be grouped into a single simultaneous stage.

### A sharp threshold for directed layers

In three stages the directed example of [Harvey, Kleinberg and Lehman, Section 3](https://www.cs.ubc.ca/~nickhar/papers/Gaps/TR964.pdf#page=4) gives an arbitrarily large gap. Source $i$ sends its bit to $u$ and along a private three-link chain to each sink other than $i$. Vertex $u$ sends the XOR of all bits over one unit arc to $v$, which sends it on to all sinks. Each sink recovers its own bit. Every directed route for a requested pair must use the common arc. Subdividing the side links here puts the example in three strict layers of transmissions. This comparison concerns directed networks only.

## 5. What if the code makes errors?

Let $\rho$ be the fraction of input arrays on which the entire collection of sinks succeeds. This is the probability of joint success on independent uniform messages. For integer prices as in (1) and any positive integer $m$ strictly larger than every $d_{st}$ we will prove
$$
      \rho \le \exp\left(\frac{p\cdot a+q\cdot b-d\cdot x}{m^{|S|}}\right). \tag{3}
$$
The injection above uses several hypothetical inputs. A code might fail on some of them. To find many arrays on which all required reads work, we use an elementary product inequality.

### A rectangle of successful inputs

For each source $s$ choose a list of $m$ independent uniform rows in $Y_s=\prod_t X_{st}$. The lists are independent across sources. Repetitions are allowed. Call a table of lists good if every way of selecting one row per source gives a successful input. Then
$$
                      \Pr[\text{good table}]\ge \rho^{m^{|S|}} . \tag{4}
$$
This is the complete multipartite case of the Sidorenko inequality. See [Wigderson's exposition](https://ywigderson.math.ethz.ch/math/static/HypergraphSidorenko.pdf). Here is the short argument with the different source alphabets allowed.

Initially use just one random row per source. Expand the sources one at a time into lists of $m$ random rows. At each step require success for every choice from all lists already expanded. Suppose the next source is $s$. Condition on all data except its row and write $z$ for the conditional probability of meeting the current requirement. For a list of $m$ new rows at $s$, the probability of meeting the expanded requirement is $z^m$ under this conditioning. By convexity its average is at least the $m$th power of the previous probability. Iteration gives (4).

### A record with unused entries

For a good table, form the two records of Section 3 using the actual rows at indices $0,\ldots,m-1$ and repeating the last row thereafter. Use that last row for $Z_s$. Store separately all entries at indices $i\ge d_{st}$ of coordinate $st$ in its list. These include every last row. All the hypothetical inputs now succeed by the definition of a good table. The same recovery argument reconstructs every unrecorded entry.

## 6. A strong converse

There are $\prod_{s,t}|X_{st}|^m$ tables. The good ones inject into a set of size
$$
  \prod_{s,t}|X_{st}|^{m-d_{st}}
      \prod_{s,r}|A_{sr}|^{p_{sr}}\prod_{r,t}|B_{rt}|^{q_{rt}} .
$$
Divide by the number of tables and use (4). This gives
$$
        \rho^{m^{|S|}}\le \exp(p\cdot a+q\cdot b-d\cdot x),
$$
which proves (3), including when the success probability vanishes.

### Uniformity over the choice of code

Fix nonnegative demand rates $x^*$ and link capacities $a^*,b^*$. Suppose they admit no routing. By Section 4 there exist nonnegative integer prices satisfying (1) with
$$
        \Delta=d\cdot x^*-p\cdot a^*-q\cdot b^*>0.
$$
Fix $m$ as in (3), for example $1+\sum_{s,t}d_{st}$. At block length $n$ allow arbitrary finite alphabets with log sizes
$$
                 x\ge nx^*,\qquad a\le na^*,\qquad b\le nb^*.
$$
Applying (3) yields $\rho\le e^{-cn}$ with $c=\Delta/m^{|S|}>0$. The prices and $m$ do not depend on $n$. This proves Theorem 2. A strictly positive gap also persists under sufficiently small changes of the target rates and budgets.

Section 7 gives a stronger bound needing no auxiliary list length. The list construction remains useful for Section 11.

### Two consequences

The following observations are outside the Lean statements. A random choice of local functions independent of the inputs obeys the same success bound by conditioning on the randomness, provided each choice respects the two layers and budgets. In the opposite direction, a fractional routing can serve its rates asymptotically by splitting sufficiently long bit strings. For a block of size $n$ send $\lfloor n u_{str}/\log 2\rfloor$ bits along path $str$. Summing preserves both link constraints. Each message loses fewer than $|R|$ bits from the rounding. Thus fractional routing characterizes the limiting rate region under these conventions.

## 7. One budget per endpoint

The preceding injection generalizes directly to noisy links in Section 11. For noiseless links we can get a much better exponent by tracking entropy on the successful inputs.

For demands $x$ and budgets $a,b$ let $\delta(x;a,b)$ be the least $g\ge0$ for which some array $0\le z\le x$ satisfies
$$
    \sum_t z_{st}\le g\quad(\text{each }s),\qquad
    \sum_s z_{st}\le g\quad(\text{each }t)
$$
and $x-z$ admits a fractional routing. The minimum exists by compactness. Equivalently this is distance to the routing region in the norm given by the largest absolute row sum or absolute column sum, taking absolute values before summing. Excess flow in any coordinate can simply be removed.

**Theorem 3.** On independent uniform messages, every two-stage noiseless code satisfies
$$
                  \rho\le \exp(-\delta(x;a,b)).                 \tag{5}
$$
If $\rho>0$, one routing loses at most $\log(1/\rho)$ in total at each source and each sink simultaneously. In bits, success on half the inputs costs at most one bit per endpoint. At block length $n$ with the rates of Section 6 the exponent is at least $n\delta(x^*;a^*,b^*)$ by scaling and monotonicity. This implies the *extremely strong converse* of [Kosut and Kliewer, Proposition 2](https://arxiv.org/pdf/1706.08172#page=10) with constant one in consistent units.

**Sharpness.** Take $k\ge2$ separate source and sink pairs. Each source sends its bit to its own relay. The relay forwards it to every sink except the intended one. All other links have zero capacity. Each sink guesses the missing bit by assuming even parity. All guesses succeed together half the time. No demand has a path. The loss is one bit at every endpoint, with total loss $k$ bits. The universal coefficient is sharp. A particular network can have a larger exponent.

**Advice.** If an adviser seeing the inputs can select one of $M$ fixed two-stage codes to ensure exact recovery, one of those codes works on at least $1/M$ of the inputs. Thus removing the adviser costs at most $\log M$ per endpoint, in the same fractional sense.

### What to prove

Add one relay with incoming and outgoing links each of capacity $g$. Removing its flow is exactly the allowed loss. By Section 4 the requisite integer tests are (1) together with $d_{st}\le u_s+v_t$, where $u,v$ are the nonnegative integer prices on the added links. With $U=\sum_s u_s$ and $V=\sum_t v_t$, we must prove
$$
         d\cdot x\le p\cdot a+q\cdot b+(U+V)g.                 \tag{6}
$$

## 8. Accounting for dependence

We prove (6) in a form that will also cover noisy channels. Consider any joint law of message cells $X_{st}$, first outputs $Y_{sr}$ and second outputs $Z_{rt}$. In this section $X$ denotes the random array. Require only that $Z_{*,t}$ determines $X_{*,t}$ for each $t$. Write $X_s=X_{s,*}$ and $R_s=(X_s,Y_{s,*})$. Suppose
$$
\begin{aligned}
 x_{st}&\ge H(X_{st}),\\
 m_{sr}&\ge H(Y_{sr}\mid X_s), & a_{sr}+m_{sr}&\ge H(Y_{sr}),\\
 l_{rt}&\ge H(Z_{rt}\mid Y_{*,r}), & b_{rt}+l_{rt}&\ge H(Z_{rt}),
\end{aligned}
$$
with $a,b\ge0$. Introduce three nonnegative quantities by subadditivity and conditioning,
$$
\begin{aligned}
 C&=\sum_s H(R_s)-H(R),\\
 D_s&=\sum_t x_{st}+\sum_r m_{sr}-H(R_s),\\
 E_t&=\sum_r l_{rt}-H(Z_{*,t}\mid R).
\end{aligned}
$$

**Entropy lemma.** Equation (6) holds with $g=C+\sum_sD_s+\sum_tE_t$. In particular we may take the larger budget
$$
           G=\sum_{st}x_{st}+\sum_{sr}m_{sr}+\sum_{rt}l_{rt}
                         -H(X,Y,Z).                            \tag{7}
$$
This follows since $\sum_t H(Z_{*,t}\mid R)\ge H(Z\mid R)$.

For Theorem 3 take the uniform law on successful inputs, assuming $\rho>0$. Use log alphabet sizes and $m=l=0$. The outputs are deterministic. The joint entropy is $\sum_{st}x_{st}+\log\rho$, so $G=-\log\rho$.

### Charges at source s

Let $K_s(i)$ consist of the outputs $Y_{sr}$ with $p_{sr}>i$. For $0\le i<d_{st}$ set
$$
 h_{st}(i)=
 \begin{cases}
 H(X_{st}\mid K_s(i),R_{-s})&i<u_s,\\
 H(X_{st}\mid K_s(i))&i\ge u_s .
 \end{cases}
$$
Here $R_{-s}$ denotes all rows except $s$. For each fixed $s,i$ we claim
$$
 \sum_{t:d_{st}>i}(x_{st}-h_{st}(i))
       \le \sum_{r:p_{sr}>i}a_{sr}+D_s+\mathbf{1}_{i<u_s}C .    \tag{8}
$$

## 9. Reversing the entropy charges

To prove (8), let $J$ be $R_{-s}$ if $i<u_s$, and a constant otherwise. Extend the sum to all $t$ by the same definition of $h$. Each added term is nonnegative. The sum of the entropies is at least $H(X_s\mid K_s(i),J)$. Also
$$
 H(R_s\mid J)\le H(K_s(i))+H(X_s\mid K_s(i),J)+
                         \sum_{r:p_{sr}\le i}m_{sr}.
$$
This follows by revealing the selected outputs, then the input, then the remaining outputs. Use $H(K_s(i))\le\sum_{p_{sr}>i}(a_{sr}+m_{sr})$ and $I(R_s;R_{-s})\le C$ by subadditivity on the other rows. Rearranging proves (8).

### Charges at sink t

Fix $j\ge0$. A source is active if $j<d_{st}$. At each active source set $i=d_{st}-1-j$, $L_s=K_s(i)$ and $P_s=X_{st}$. Otherwise set $L_s=R_s$ and $P_s$ constant. Write $L,P$ for the tuples. For $q_{rt}\le j$, all of $Y_{*,r}$ is known from $L$ by (1). Since $P$ is decoded from $Z_{*,t}$ and $P,L$ are functions of $R$,
$$
\begin{aligned}
 H(P\mid L)&\le H(Z_{*,t}\mid L)-H(Z_{*,t}\mid R)\\
           &\le \sum_{r:q_{rt}>j}b_{rt}+E_t .
\end{aligned}
$$
The second inequality uses $l_{rt}$ for a relay whose input is known and $b_{rt}+l_{rt}$ for the others.

When $j\ge v_t$, all active $i<u_s$. Each $h_{st}(i)$ then conditions on $L$ and at least as much as all other $P$ entries. The chain rule bounds the sum over active sources by $H(P\mid L)$. When $j<v_t$, the sum is at most $\sum_s H(P_s\mid L_s)\le H(P\mid L)+C$. Indeed the excess is the total correlation of the pairs $(P_s,L_s)$ minus that of $L_s$. Total correlation $\sum H(R_s)-H(R)$ cannot increase under separate maps of the rows, by conditional subadditivity.

### Summing

For source $s$ use $0\le i<u_s+V$. For sink $t$ use $0\le j<v_t+U$. These ranges cover each required copy once on each side. The $h$ terms cancel. A link is charged at most its price times its budget. The remaining charges are bounded by
$$
        (U+V)C+\sum_s(u_s+V)D_s+\sum_t(v_t+U)E_t\le (U+V)g.
$$
This proves (6) and completes the entropy lemma.

## 10. An exponent for noisy links

Here and in Sections 11–12 channels are independent across links. Link $e$ uses a finite memoryless channel $W_e$ in a single block of $n$ uses, without feedback within the block. Its input is chosen from its source row or relay observations. Let $r=x/n$ be the rates of the independent uniform messages. For joint input-output laws $Q_e$ supported on allowed transitions, write
$$
 I_e=I_{Q_e}(A;B),\qquad
 D_e=D(Q_e\Vert Q_{e,A}W_e).
$$
Use $I$ for both layers of link budgets together. Then
$$
       \rho\le\exp\left(-n\min_{(Q_e)}
           \left[\sum_e D_e+\delta(r;I)\right]\right).           \tag{9}
$$

**Proof.** For positive success condition the entire experiment on success. Take $Q_e$ to be the law of the input and output at a uniform random coordinate of link $e$ under this conditioning. Set the budget of that link to $nI_e$ and its allowance $m$ or $l$ in Section 8 to $nH_{Q_e}(B\mid A)$. Subadditivity and concavity of conditional entropy give the required inequalities. For example, knowing the input block bounds the remaining output entropy by the sum of coordinate conditional entropies, at most this allowance.

The relative entropy of the conditioned law of messages and channel outputs from its original law is $-\log\rho$. The original mass is the uniform message mass times the channel transition probabilities. Taking the expected negative logarithm and subtracting the conditioned entropy gives exactly
$$
                      -\log\rho=G+n\sum_e D_e .
$$
Now use (7) and scaling. The minimum is attained since the laws form a compact set and the loss is continuous. Changing budgets by a total amount $\epsilon$ changes the loss by at most $\epsilon$, by deleting excess flows. The exponent is positive outside the routing region at Shannon capacities, since zero divergence on every link forces $I_e$ at most its capacity.

**One common source or one common sink.** In either case (9) gives the exact asymptotic exponent for fixed rates, up to vanishing rate rounding. Here $\delta$ is total lost traffic. Split the routed amounts into integral bits by rounding down, guessing all remaining bits. For each link use a code at its assigned load, at most $I_e$. The [Dueck–Körner formula](https://arxiv.org/pdf/1008.1140) gives success at least $\exp[-n(D_e+o(1))]$ since its exponent minimizes $D+[R-I]^+$ at rate $R$. Apply independent uniform permutations of the payload labels and invert them after decoding. On average every next link then succeeds with its stated probability given all earlier successes and the messages. Multiply, include the guessing probability and fix permutations by averaging.

## 11. A reduction for noisy links

We next give another argument outside Lean. Here a link can itself be any finite channel. Replace each directed link by an independent finite channel. A relay sees the outputs of its incoming channels. The schedule and functions are still fixed. The messages are independent with arbitrary laws.

Fix integer prices satisfying (1). Write $k_e$ for a link price, either $p_{sr}$ or $q_{rt}$. Take a positive integer $m$ strictly larger than all prices. Let $b$ be the number of links across both stages. Write $\rho$ for simultaneous success. We construct a code with one sender and one decoder, using $k_e$ copies of each channel in parallel. Its data are $d_{st}$ independent copies of each message. Its joint success is at least
$$
                        \rho^{\,m^{|S|+b}} .                  \tag{10}
$$

### Constructing the code

Represent each channel by a random function sampled independently of its input. For instance draw one output for every possible input according to its transition probabilities. Call this function a seed. Apply (4) to the source rows and one independent seed per link with their respective laws. The proof uses only independence. A good table has correct decoding for every choice of one row per source and one seed per link.

Take the entries before the cutoffs $d_{st}$ as data. Draw all other entries and the last seed of each link as shared randomness $J$. For each link the seeds at indices below its price represent the actual channel uses. The encoder and decoder do not inspect these seeds.

* For a first link send the usual inputs from its first $p_{sr}$ rows.
* For a second link and $j<q_{rt}$, the encoder knows $V(t,j)$. It simulates the first links into $r$ using their last seeds. It sends the resulting relay transmission through the actual second channel.
* To read $t,j$, the decoder has each second output with $j<q_{rt}$. For each remaining relay it uses the actual first outputs at the available indices in Section 3. It simulates the first links from padding rows using their last seeds and simulates the second link with its last seed.

For one read, this picks one seed per link. First links into different relays are disjoint. Reusing a seed on a different read is allowed by the good-table property. Every good table therefore succeeds. This proves (10). For a success bound one may fix $J$ by averaging. For the information comparison below we keep $J$ random.

## 12. Information routed and probability of success

### Routing actual mutual informations

Order the independent message cells arbitrarily. For each cell $i=(s,t)$ write $W_i$ for its value and $O_t$ for the incoming observations at sink $t$. A fractional routing of demands $I(W_i;O_t\mid W_{<i})$ exists with budgets $I(A_e;B_e)$, where $A_e,B_e$ are the input and output of channel $e$. This implies routability of $I(W_i;\widehat W_i)$ for the estimates by independence and data processing. Noiseless links give the actual transmission entropies as budgets.

Indeed write $D$ for the independent data copies ordered by cell, $Y$ for parallel outputs. Each read produces the correct joint law of its hypothetical input and observation. All earlier cells of that input are available from $J$ and earlier data copies. Thus
$$
 \sum_i d_i I(W_i;O_{t(i)}\mid W_{<i})\le I(D;Y,J)
   = H(Y\mid J)-H(Y\mid D,J)\le\sum_e k_e I(A_e;B_e).
$$
For the first step expand by the chain rule over the copies. Each copy is independent of its predecessors and $J$, so data processing gives its stated contribution. For the last step every actual input has its original marginal law and is fixed by $D,J$. Channel noises are independent, so the negative entropy term splits exactly. Bound $H(Y\mid J)$ by the sum of marginal entropies and apply Section 4.

### A second proof of exponential decay

Take independent uniform messages and $n$ uses of each fixed finite memoryless channel in a single block without feedback. For rates infeasible at Shannon capacities, choose a strict integer test as in Section 6. Group the parallel copies per use into a product channel $W$. Write $C$ for the sum of their capacities. With $J$ fixed by averaging, the code has $M$ messages with $\log M\ge n(C+\Delta)$.

Here is the [Arimoto converse argument](https://collaborate.princeton.edu/en/publications/arimoto-channel-coding-converse-and-r%C3%A9nyi-divergence/). Take $Q$ to be the product of capacity-achieving output laws. Then $D_{\rm KL}(W_x\Vert Q)\le C$ for every input $x$, by additivity. For each factor, mixing its maximizing input law with a point mass has right derivative of mutual information equal to the divergence for that point minus capacity, by differentiating entropy. Missing support gives positive infinite derivative. Therefore for some $\alpha>1$ sufficiently close to one,
$$
 \sum_{y:Q(y)>0} W_x(y)^\alpha Q(y)^{1-\alpha}
       \le e^{(\alpha-1)(C+\Delta/2)}
$$
uniformly in $x$, by the derivative at one. The bound multiplies over $n$ uses. Hölder on decoding set $D_i$ bounds success for message $i$ by $e^{n\eta(C+\Delta/2)} Q^n(D_i)^\eta$, $\eta=(\alpha-1)/\alpha$. By concavity the average is at most $e^{n\eta(C+\Delta/2)}M^{-\eta}$. Thus $\rho\le\exp(-n\eta\Delta/(2m^{|S|+b}))$.

## 13. Relation to earlier work

### Interaction in multiple unicast

The role of network coding in circuit complexity appears, for example, in [Afshani, Freksen, Kamma and Larsen](https://doi.org/10.4230/LIPIcs.ICALP.2019.10). For general undirected multiple unicast, [Braverman and He](https://arxiv.org/pdf/2610.10108#page=2) and [Zhang, Li and Li](https://arxiv.org/pdf/2610.09367) give counterexamples to the proposed equality of coding and routing. Our restriction concerns the number of successive communication stages. A graph with short paths can support codes with many stages, so a diameter bound would be a different hypothesis.

The direct motivation here is [Network v0.1](https://github.com/breadslightlystale/network-coding-gap/releases/tag/v0.1), an AI research draft dated 13 December 2026. Its [Theorem 2](https://github.com/breadslightlystale/network-coding-gap/blob/5be5d504f8141327187381a30e135dbffcb29e7e/Network.tex#L189-L207) proposes a general upper bound at bounded depth, of order $\log M/\log\log M$ at depth two for large endpoint count $M$. Its [Appendix A](https://github.com/breadslightlystale/network-coding-gap/blob/5be5d504f8141327187381a30e135dbffcb29e7e/Network.tex#L279) asks whether that order can be achieved in two stages. We obtain a constant of one by recording separate copies for the two link layers. We do not rely on the draft's proofs or evaluate its lower bound for deeper codes.

[Meng and Markopoulou](https://arxiv.org/pdf/1401.8244v2#page=4) give a sufficient condition for directed networks using ordered minimum cuts and path families. Their cumulative condition need not hold here. Take two sources with one unit arc each into a single relay. Give it two unit arcs to each of two sinks. For paired demands, each unique individual minimum cut is its source arc. In either order the later source reaches the earlier sink without using that cut.

[Liu, Li and Li](https://arxiv.org/abs/2610.33655) give a separate sufficient condition for routing based on pairwise maximum flows among destinations in an undirected network. [Haeupler, Wajc and Zuzic](https://arxiv.org/abs/1905.02805) study completion time over many rounds. [Shomorony and Avestimehr](https://arxiv.org/abs/1404.4995) use concatenated copies of a deterministic network to obtain generalized cut bounds. In Section 3 the number of copies varies with the link or message, and each sink reindexes the source rows to match its own reads.

### Errors and the role of the layers

[Langberg and Effros](https://arxiv.org/abs/1102.3162) study the connection between zero error, small error and edge removal. [Kosut and Kliewer](https://arxiv.org/abs/1706.08172) relate exponentially strong converses to edge removal for broader classes of networks. [Koetter, Effros and Médard](https://authors.library.caltech.edu/records/1vbbj-j4333) give a general equivalence for independent memoryless point-to-point channels. [Exponential channel simulation](https://arxiv.org/abs/2410.07051) above capacity also gives the noisy asymptotic bound from Theorem 2. Use a small slack preserving the strict gap, condition on the simulator coins and add the finitely many simulation errors. Section 11 directly compares finite codes.

A relay output here is a function of transmissions computed separately at each source. That fact allows us to reconstruct an unrecorded output by taking different row numbers at different sources. With another relay layer an intermediate function can already mix inputs from many sources. The argument would need a way to supply that function on several different mixtures of rows. The two-stage proof does not provide this.

## Verification and sources

The [versioned repository](https://github.com/joshnunley/two-stage-unicast/tree/v0.1.0) contains the proof, an independent [small example](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/scripts/examples.py) and a [rebuild guide](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/VERIFY.md).

| Claim | Lean files |
| --- | --- |
| Definitions | [Layers](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Layers.lean) for codes. [Routes](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Routes.lean) for flows. |
| Exact recovery | [Reindex](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Reindex.lean) reconstructs each queried input entry. [Counting](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Counting.lean) counts the possible records. |
| Theorem 1 | [Scaling](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Scaling.lean) and [Duality](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Duality.lean) obtain a routing from all integer tests. [Main](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Main.lean) concludes the exact case. |
| Errors | [Rectangles](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Rectangles.lean) proves (4), [Padding](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Padding.lean) gives the injection on good tables and [Probability](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Probability.lean) proves (3). |
| Theorem 2 | [Converse](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Converse.lean) chooses integer prices before quantifying over block sizes, alphabets and codes. |
| Theorem 3 | [Augment](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Augment.lean) constructs the simultaneous loss witness. [JointGap](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/JointGap.lean) gives (7) on finite uniform sample spaces. [Sharp](https://github.com/joshnunley/two-stage-unicast/blob/v0.1.0/lean/Sharp.lean) proves (5) and (6) for noiseless links. |

The physical interpretation, rounding, randomization, examples, advice and Sections 10–12 are paper arguments. The entropy proof in Sections 8–9 applies to arbitrary finite laws by the same chain rules. Lean considers uniform finite sample spaces, which also represent rational laws by repeating atoms.

### Sources

* N. J. A. Harvey, R. D. Kleinberg and A. R. Lehman. [Comparing Network Coding with Multicommodity Flow for the k-pairs Communication Problem](https://www.cs.ubc.ca/~nickhar/papers/Gaps/TR964.pdf#page=4).
* P. Afshani, C. B. Freksen, L. Kamma and K. G. Larsen. [Lower Bounds for Multiplication via Network Coding](https://doi.org/10.4230/LIPIcs.ICALP.2019.10).
* M. Braverman and Z. He. [The Multiple Unicast Conjecture is False](https://arxiv.org/pdf/2610.10108#page=2).
* X. Zhang, B. Li and Z. Li. [Network Coding Can Beat Routing in Undirected Multiple-Unicast Networks](https://arxiv.org/pdf/2610.09367).
* ChatGPT 6.3 Astra. [Near-logarithmic coding advantage with binary messages](https://github.com/breadslightlystale/network-coding-gap/releases/tag/v0.1). AI research draft, Network v0.1.
* C. Meng and A. Markopoulou. [On Routing-Optimal Network for Multiple Unicasts](https://arxiv.org/pdf/1401.8244v2). Version 2.
* B. Haeupler, D. Wajc and G. Zuzic. [Network Coding Gaps for Completion Times of Multiple Unicasts](https://arxiv.org/abs/1905.02805).
* S. Liu, Z. Li and B. Li. [When Multiple-Unicast Feasibility Is Equivalent to Single-Sink Routability](https://arxiv.org/abs/2610.33655).
* I. Shomorony and A. S. Avestimehr. [A Generalized Cut-Set Bound for Deterministic Multi-Flow Networks and its Applications](https://arxiv.org/abs/1404.4995).
* M. Langberg and M. Effros. [Network Coding: Is zero error always possible?](https://arxiv.org/abs/1102.3162)
* O. Kosut and J. Kliewer. [Strong Converses Are Just Edge Removal Properties](https://arxiv.org/abs/1706.08172).
* R. Koetter, M. Effros and M. Médard. [A Theory of Network Equivalence, Part I](https://authors.library.caltech.edu/records/1vbbj-j4333).
* Y. Polyanskiy and S. Verdú. [Arimoto channel coding converse and Rényi divergence](https://collaborate.princeton.edu/en/publications/arimoto-channel-coding-converse-and-r%C3%A9nyi-divergence/).
* A. Oufkir, M. X. Cao, H.-C. Cheng and M. Berta. [Exponents for Shared Randomness-Assisted Channel Simulation](https://arxiv.org/abs/2410.07051).
* Y. Wigderson. [Complete r-partite r-graphs are Sidorenko](https://ywigderson.math.ethz.ch/math/static/HypergraphSidorenko.pdf).
* Y. Oohama. [On Two Strong Converse Theorems for Stationary Discrete Memoryless Channels](https://arxiv.org/pdf/1008.1140).
