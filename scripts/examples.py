"""Independent finite checks of reverse indexing, table density and error counting."""
from fractions import Fraction
from itertools import product

S = R = range(2)
T = range(3)
P = ((1, 2), (2, 1))
Q = ((1, 1, 0), (0, 1, 0))
D = tuple(tuple(min(P[s][r] + Q[r][t] for r in R) for t in T) for s in S)
ZERO = (0, 0, 0)


def send(row, r):
    x, y, z = row
    return (x ^ (y & z),) if r == 0 else (y, z)


def relay(r, t, packet):
    if r == 0:
        return tuple(w[0] for w in packet) if t == 0 else ()
    return tuple((w[0] & w[1]) if t == 0 else w[t-1] for w in packet)


def read(t, packet):
    if t == 0:
        return tuple(x ^ y for x, y in zip(*packet))
    return packet[1]


def make_record(values):
    def row(s, i):
        return tuple(values.get((s, t, i), 0) for t in T)

    first = {(s, r, i): send(row(s, i), r)
             for s in S for r in R for i in range(P[s][r])}
    second = {}
    for r, t in product(R, T):
        for j in range(Q[r][t]):
            rows = [row(s, D[s][t] - 1 - j) if j < D[s][t] else ZERO for s in S]
            second[r, t, j] = relay(r, t, [send(w, r) for w in rows])
    return first, second


def recover(first, second):
    result = {}
    for t in T:
        for j in range(max(D[s][t] for s in S)):
            output = []
            for r in R:
                if j < Q[r][t]:
                    output.append(second[r, t, j])
                else:
                    data = [first[s, r, D[s][t]-1-j] if j < D[s][t]
                            else send(ZERO, r) for s in S]
                    output.append(relay(r, t, data))
            for s, bit in enumerate(read(t, output)):
                if j < D[s][t]:
                    result[s, t, D[s][t]-1-j] = bit
    return result


def exact():
    keys = [(s, t, i) for s, t in product(S, T) for i in range(D[s][t])]
    seen = set()
    for bits in product(range(2), repeat=len(keys)):
        values = dict(zip(keys, bits))
        a, b = make_record(values)
        assert recover(a, b) == values
        assert sum(map(len, a.values())) == 9 and sum(map(len, b.values())) == 4
        seen.add((tuple(a.values()), tuple(b.values())))
    assert len(seen) == 2**len(keys)
    print(f"Nonlinear code, {D}, {len(keys)} input bits, 13 record bits, {len(seen)} exact recoveries.")


def cuts():
    # A,C across relays 1,2,3 to a,b as in section 2.
    first = ((1, 1, 0), (0, 1, 1))
    second = ((1, 1), (1, 0), (0, 1))
    demand = ((1, 1), (1, 0))
    for left in product((0, 1), repeat=2):
        for relay_side in product((0, 1), repeat=3):
            for right in product((0, 1), repeat=2):
                capacity = sum(first[s][r] * left[s] * (1 - relay_side[r])
                               for s in S for r in range(3))
                capacity += sum(second[r][t] * relay_side[r] * (1 - right[t])
                                for r in range(3) for t in range(2))
                needed = sum(demand[s][t] * left[s] * (1 - right[t])
                             for s in S for t in range(2))
                assert needed <= capacity
    p = [[int(not first[s][r] or (s, r) == (0, 0)) for r in range(3)] for s in S]
    q = [[int(not second[r][t] or (r, t) == (1, 0)) for t in range(2)] for r in range(3)]
    assert all(demand[s][t] <= p[s][r] + q[r][t]
               for s in S for r in range(3) for t in range(2))
    budget = sum(p[s][r] * first[s][r] for s in S for r in range(3))
    budget += sum(q[r][t] * second[r][t] for r in range(3) for t in range(2))
    assert budget == 2 < sum(map(sum, demand))
    print("All 128 directed cuts passed, weighted capacity 2 against weighted demand 3.")


def rectangles():
    # Three sources, two possible rows each, lists of length two with repetitions.
    triples = list(product(range(2), repeat=3))
    tables = list(product(list(product(range(2), repeat=2)), repeat=3))
    corners = [set(product(*v)) for v in tables]
    for mask in product(range(2), repeat=len(triples)):
        good = {x for bit, x in zip(mask, triples) if bit}
        prob = Fraction(sum(box <= good for box in corners), len(tables))
        assert prob >= Fraction(len(good), len(triples)) ** 8
    print("Rectangle bound, 256 success sets and 64 tables per set, all inequalities passed.")


def errors():
    # Three bits are requested, only the first two pass the relay, the third is guessed.
    # Use d=p=1, q=0 and m=2. The link alphabet for p has size four.
    for guess in product((0, 1), repeat=4):
        success = sum(guess[2*x+y] == z for x, y, z in product(range(2), repeat=3))
        assert Fraction(success, 8) ** 2 <= Fraction(4, 8)
    print("Error bound, 16 decoders, success 1/2, squared success at most 1/2.")


def noisy():
    # One sink, two sources A,B with d=(1,2), and two relays. The first
    # receives A through a binary mask and B without noise. The second
    # receives A through a separate mask and B without noise. The relay
    # outputs (XOR, A) go through independent binary masks at the sink.
    # Prices p=((1,0),(2,1)), q=(0,1). Three draws per variable, index
    # two reserved for each unused row or spare seed. All bits are fair.
    from collections import Counter
    bits = (0, 1)

    def ordinary(a, b, u, v, g, h):
        y = ((a & u) ^ b) & g
        z = (a & v) & h
        return a, b, z, y ^ z

    single = list(product(bits, repeat=6))
    law = Counter(ordinary(*x) for x in single)
    bad = [x for x in single if ordinary(*x)[2:] != x[:2]]
    full = 2**18
    recovered = [Counter(), Counter()]
    good = wins = total = 0
    for table in product(list(product(bits, repeat=3)), repeat=6):
        a, b, u, v, g, h = table
        # The only noisy uses that count towards the parallel budget
        # are A to relay 1 (seed u[0]) and relay 2 to sink (seed h[0]).
        # The B links send b[0], b[1] and b[0] without noise.
        first = a[0] & u[0], b[0], b[1], b[0]
        second = (a[0] & v[2]) & h[0]
        # Query 0 aligns (a0,b1). Query 1 aligns (a2,b0).
        y0 = (first[0] ^ first[2]) & g[2]
        z0 = second
        y1 = ((a[2] & u[2]) ^ first[1]) & g[2]
        z1 = (a[2] & v[2]) & h[2]
        recovered[0][a[0], b[1], z0, y0 ^ z0] += 1
        recovered[1][a[2], b[0], z1, y1 ^ z1] += 1
        success = (z0, y0 ^ z0, y1 ^ z1) == (a[0], b[1], b[0])
        box = not any(all(bit in col for col, bit in zip(table, row)) for row in bad)
        assert not box or success
        total += 1
        good += box
        wins += success
    assert total == full
    for counts in recovered:
        assert counts == Counter({x: n * (full // len(single)) for x, n in law.items()})
    assert Fraction(wins, full) >= Fraction(good, full) >= (
        Fraction(len(single) - len(bad), len(single)) ** (3**6))
    print(f"Noisy reduction, {full} tables, {good} good, {wins} successful, both read laws exact.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O so assertions run.")
    exact()
    cuts()
    rectangles()
    errors()
    noisy()
