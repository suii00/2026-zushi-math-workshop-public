"""An alternative period of a single CN(6,2) layer. Python 3.12."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "research-round-26" / "simplicial"))
import tail

B, H, P = 42, 8192, 512
MASK = 1 << B
BASE, FIXED = 0x5e323, 0x5e303
CYCLE = (0x4e323, 0x8005e323, 0x5e327)
PERIODIC = {BASE, FIXED, *CYCLE}


def step(x, allowed):
    hits = 0 if x & 1 else allowed & ~x
    edge = hits & -hits
    return (x | edge) >> 1, edge.bit_length()-1


def walk(x, inputs):
    choices = []
    for allowed in inputs:
        x, d = step(x, allowed)
        choices.append(d)
    return x, choices


def period(row):
    return next(p for p in range(1, len(row)+1)
                if not len(row) % p and row[p:] == row[:-p])


def inputs_and_outputs():
    tail.CAP = B
    state = [tail.EMPTY]*(B+6)
    inputs, outputs = [], []

    def boundary():
        return sum((state[d+1][7] >> B & 1) << d for d in range(B))

    for h in range(H+3*P):
        if h == H:
            saved = state.copy()
            x = boundary()
            assert x == BASE
        left = tuple(state[1][m] for m in tail.SWAP)
        allowed, chosen = 0, -1
        for d in range(B+4):
            up = state[d+1]
            q = tail.complete(up, left)
            if h >= H and d <= B:
                blocked = ((left[6] | up[5] | left[3] | up[3] | q[3]) & MASK
                           or q[5] or q[6] or q[7] & (MASK-1))
                if not blocked:
                    allowed |= 1 << d
                if q[7] & MASK:
                    assert chosen < 0
                    chosen = d
            left = tuple(a | b for a, b in zip(left, q))
            state[d] = tuple(a | b for a, b in zip(up, q))
        if h >= H:
            assert not allowed & 1
            x, d = step(x, allowed)
            assert x == boundary() and chosen == d
            inputs.append(allowed)
            outputs.append(chosen)
    assert state == saved
    assert period(inputs) == period(outputs) == P
    print("input period", P, "allowed edges", sum(a.bit_count() for a in inputs[:P]))
    return inputs[:P], outputs[:P]


def orbits(inputs, outputs):
    def advance(x):
        return walk(x, inputs)[0]

    assert advance(BASE) == BASE and advance(FIXED) == FIXED
    tour = []
    for i, x in enumerate(CYCLE):
        y, out = walk(x, inputs)
        assert y == CYCLE[(i+1) % 3] and (x ^ BASE).bit_count() == 1
        tour.extend(out)
    assert period(tour) == 3*P
    varying = [d for d in range(1, B+1)
               if period([v == d for v in tour]) % 3 == 0]
    assert all(period([v == d for v in tour]) == 3*P for d in varying)
    print("period 1536 gaps", *varying)
    print("gap 5 counts in 1536 rows", 3*outputs.count(5), tour.count(5))
    assert walk(0, inputs[5:])[0] == CYCLE[1]

    # Independent check by growing the recurrent set one neighbor at a time.
    def expand(found):
        edge = {y for x in found for j in range(B)
                if (y := x ^ (1 << j)) not in found}
        move = {x: advance(x) for x in edge}
        assert set(move.values()) <= edge | found
        while True:
            image = {move[x] for x in edge} - found
            assert image <= edge
            if image == edge:
                return found | edge
            edge = image

    assert expand({BASE}) == PERIODIC
    assert expand(PERIODIC) == PERIODIC

    def count(seeds):
        which = Counter()
        for x in seeds:
            y = advance(advance(x))
            assert y in PERIODIC
            which[2 if y in CYCLE else int(y == FIXED)] += 1
        return tuple(which[i] for i in range(3))

    single = count(BASE ^ (1 << i) for i in range(B))
    empty = count(walk(0, inputs[r:])[0] for r in range(P))
    print("single flips and empty starts", single, empty)
    assert single == (0, 9, 33) and empty == (256, 92, 164)


def grouped(inputs):
    # Each key stands for the cube with ones at x, free bits at u, zeros
    # elsewhere. Its multiplicity is the number of histories per assignment.
    groups = {(0, MASK-1): 1}
    failures = Counter()
    largest = 0
    first = None
    for r, allowed in enumerate(inputs*2):
        following = defaultdict(int)
        for (x, u), n in groups.items():
            if (x | u) & 1:
                # Current vertex is occupied. If unknown, also take the
                # branch where it is empty, handled below.
                following[x >> 1, u >> 1] += n
                if x & 1:
                    continue
            possible = allowed & ~x
            while possible:
                bit = possible & -possible
                possible -= bit
                x |= bit
                if u & bit:
                    u ^= bit
                    # Empty: choose it. Occupied: continue scanning.
                    following[x >> 1, u >> 1] += n
                else:
                    break
            else:
                failures[r] += n << (u >> 1).bit_count()
            following[x >> 1, u >> 1] += n
        groups = following
        largest = max(largest, len(groups))
        assert sum(n << u.bit_count() for (x, u), n in groups.items()) == MASK
        if r+1 >= B:
            assert not any(u for x, u in groups)
            if len(groups) == 5 and first is None:
                first = r+1
        if r+1 in (B, P, 933, 934, 2*P):
            print("rows", r+1, "images", len(groups))
    image = {x: n for (x, u), n in groups.items()}
    assert set(image) == PERIODIC and first == 934
    print("largest number of groups", largest)
    for x in [BASE, FIXED, *CYCLE]:
        print(hex(x), image[x])
    cycle_count = sum(image[x] for x in CYCLE)
    print("three-cycle basin", cycle_count)
    assert image[BASE] == MASK//2 and cycle_count == 1868979996124
    assert failures == {3: 32}
    for j in range(32):
        x = (MASK-512) | (j << 4)
        y, v = walk(x, inputs[:3])
        assert v == [42]*3 and not y & 1 and not inputs[3] & ~y
    print("unmatched row and cases", *next(iter(failures.items())))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    data, actual = inputs_and_outputs()
    orbits(data, actual)
    grouped(data)
