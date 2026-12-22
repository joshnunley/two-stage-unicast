"""Small exact-arithmetic examples only. No output is used as a proof input."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import prod


def require(test, msg):
    if not test:
        raise ValueError(msg)


def reverse(d, p, q):
    require(all(type(x) is int and x >= 0 for x in (d,p,q)), "invalid price")
    require(d <= p+q, "uncovered path")
    return [('second', j) if j < q else ('first', d-1-j) for j in range(d)]


def simultaneous(x, lost, g):
    require(g >= 0, "negative loss budget")
    require(len(x) == len(lost) and all(len(row)==len(x[0]) for row in x+lost), "shape")
    for row,drop in zip(x,lost):
        require(all(0 <= z <= y for y,z in zip(row,drop)), "cell")
        require(sum(drop) <= g, "sender")
    require(all(sum(column) <= g for column in zip(*lost)), "receiver")


def parity():
    for k in range(2,10):
        wins = 0
        for w in product(range(2), repeat=k):
            guesses = [sum(w[:i]+w[i+1:]) % 2 for i in range(k)]
            wins += tuple(guesses) == w
        require(2*wins == 2**k, "joint success")
        x = [[int(s==t) for t in range(k)] for s in range(k)]
        simultaneous(x,x,1)
        for i,r in product(range(k),repeat=2):
            require(not (i==r and r!=i), "open diagonal path")
    print("Parity k=2..9, all words, half joint success, one bit lost per endpoint.")


def channel_law():
    # Two independent uses of two cascaded binary symmetric channels.
    # Repeat the input bit, forward both received letters, decide by AND.
    # BSC 1/3 and BSC 1/4
    # are represented with 12 elementary outcomes, so 12^2 noise pairs per block.
    world = defaultdict(int)
    for x,u,v,g,h in product(range(2),range(3),range(3),range(4),range(4)):
        y = x ^ (u==0), x ^ (v==0)
        z = y[0] ^ (g==0), y[1] ^ (h==0)
        world[(x,y,z)] += 1
    counts = {w:c for w,c in world.items() if (w[2][0] & w[2][1]) == w[0]}
    m = sum(counts.values())
    rho = F(m,sum(world.values()))
    # Represent every logarithm by its argument, clearing denominators
    # with m. H(X,Y,Z) under success uses actual multiplicities.
    joint = prod(F(m,c)**c for c in counts.values())
    noise = divergence = F(1)
    for layer,err in enumerate((F(1,3),F(1,4))):
        pairs = defaultdict(int)
        inputs = defaultdict(int)
        for (x,y,z),c in counts.items():
            for a,b in (zip((x,x),y) if layer==0 else zip(y,z)):
                pairs[a,b] += c
                inputs[a] += c
        require(sum(pairs.values())==2*m,"uniform coordinate normalization")
        for (a,b),c in pairs.items():
            q = F(c,inputs[a])
            noise *= (1/q)**c
            divergence *= (q/(err if a!=b else 1-err))**c
    gap = 2**m * noise / joint
    require(gap >= 1 and divergence >= 1, "wrong sign")
    require(rho**(-m) == gap*divergence, "likelihood split")
    require(divergence != 1, "degenerate check")
    print(f"Two BSC links, n=2, {m} successes out of 288, rho={rho}. Exact KL identity passed.")
    return rho,m,gap,divergence


def reject(msg, test):
    try:
        test()
    except ValueError as err:
        require(str(err)==msg, "wrong rejection")
        return
    raise RuntimeError("accepted " + msg)


def main():
    reads = reverse(5,2,3)
    require(reads == [('second',0),('second',1),('second',2),('first',1),('first',0)],"index")
    print("d=5 p=2 q=3",reads)
    parity()
    rho,m,gap,divergence = channel_law()
    reject("invalid price",lambda: reverse(1,-1,2))
    reject("uncovered path",lambda: reverse(6,2,3))
    reject("negative loss budget",lambda: simultaneous([],[],-1))
    reject("sender",lambda: simultaneous([[1,1]],[[1,1]],1))
    reject("receiver",lambda: simultaneous([[1],[1]],[[1],[1]],1))
    reject("cell",lambda: simultaneous([[0]],[[1]],1))
    reject("missing divergence",lambda: require(rho**(-m)==gap,"missing divergence"))
    reject("reversed sign",lambda: require(rho**(-m)==gap/divergence,"reversed sign"))
    print("Rejected all eight invalid checks.")


if __name__ == "__main__":
    main()
