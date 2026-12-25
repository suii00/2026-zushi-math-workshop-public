"""Problem 13. Finite proof of the seventeen-vertex head lemma.

Only the head and its boundary are represented. A set bit is a peg.
All arithmetic is integral. Each generated potential is verified locally
before using it for an assertion about every play. See Seventeen.md.
"""
from heapq import heapify, heappop, heappush

N = 17
FULL = (1 << N) - 1
LOCKED = 1 << N
ROOT = 1
EDGES = []
for x in (1, 9):
    y = x + 1
    EDGES.extend(((0, x), (x, y)))
    for a in (x + 2, x + 5):
        EDGES.extend(((y, a), (a, a + 1), (a + 1, a + 2)))

EDGE_MASKS = [(1 << a) | (1 << b) for a, b in EDGES]
JUMPS = []
for a, b in EDGES:
    for src, mid in ((a, b), (b, a)):
        for c, d in EDGES:
            if mid == c or mid == d:
                dst = d if mid == c else c
                if dst != src:
                    take = (1 << src) | (1 << mid)
                    JUMPS.append((take, take | (1 << dst)))

CHILDREN = [1 << x for x in range(N) if (0, x) in EDGES or (x, 0) in EDGES]
INDEPENDENT = [s for s in range(FULL + 1) if all(s & e != e for e in EDGE_MASKS)]


def require(cond):
    if not cond:
        raise ValueError("potential verification failed")


def steps(state, y):
    # Edge lengths are twice the cost plus the decrease in head pegs.
    for take, triple in JUMPS:
        if state & triple == take:
            yield state ^ triple, 1
    # The first crossing from a head with the initial hole must be F or S.
    s = state & FULL
    if not s & ROOT:
        yield s | ROOT, 1 + 2 * y  # F
    else:
        if not state & LOCKED:
            yield s ^ ROOT, 3 - 2 * y  # E
        for bit in CHILDREN:
            if not s & bit:
                yield s ^ ROOT ^ bit, 2  # S
            elif not state & LOCKED:
                yield s ^ ROOT ^ bit, 0  # R


def verify(y, inside):
    sources = ([LOCKED | (FULL ^ (1 << x)) for x in range(N)]
               if inside else [FULL])
    # Generate a candidate lower bound using nonnegative distances.
    infinity = 10**9
    d = [infinity] * (2 * LOCKED)
    queue = [(0, s) for s in sources]
    heapify(queue)
    for s in sources:
        d[s] = 0
    while queue:
        cost, s = heappop(queue)
        if cost != d[s]:
            continue
        for t, length in steps(s, y):
            if cost + length < d[t]:
                d[t] = cost + length
                heappush(queue, (d[t], t))

    # Local verification. No assumption about optimality is needed.
    for s in sources:
        require(d[s] == 0)
    seen = checks = 0
    for s, v in enumerate(d):
        if v != infinity:
            seen += 1
            for t, length in steps(s, y):
                checks += 1
                require(d[t] != infinity and d[t] - v <= length)

    initial = N - int(inside)
    lower = [infinity] * 3
    for s in INDEPENDENT:
        g = s.bit_count()
        if g < 8 or (g == 8 and s & ROOT):
            continue
        for state in (s, s | LOCKED):
            if d[state] != infinity:
                twice = d[state] - (initial - g)
                require(twice >= (4 if g == 8 else 8 * (g - 8)))
                lower[g - 8] = min(lower[g - 8], twice)
    print("inside" if inside else "outside", y, seen, checks, lower)


def examples():
    # Internal jumps give (source, middle, destination). A single
    # destination denotes S, and an empty tuple denotes E.
    def replay(hole, moves):
        state = LOCKED | (FULL ^ (1 << hole))
        for move in moves:
            if len(move) == 3:
                t = state ^ sum(1 << k for k in move)
                src, mid, dst = move
                require(state & (1 << src) and state & (1 << mid)
                        and not state & (1 << dst))
                require(all(((1 << a) | (1 << b)) in EDGE_MASKS
                            for a, b in ((src, mid), (mid, dst))))
            elif move:
                t = (state & FULL) ^ ROOT ^ (1 << move[0])
            else:
                # The example begins with E only after relaxing the lock.
                t = (state & FULL) ^ ROOT
                require(state & LOCKED)
                require(all(u != t for u, _ in steps(state, 1)))
                state &= FULL
            require(any(u == t for u, _ in steps(state, 1)))
            state = t
        require(state in INDEPENDENT and not state & ROOT)
        return state.bit_count()

    def branch(x):
        y, a, b = x + 1, x + 2, x + 5
        return [(y, x, 0), (a + 1, a, y), (b, y, a), (b + 2, b + 1, b)]

    require(replay(4, [(), (10, 9, 0), (1, 0, 9), (6, 2, 1),
                       (8, 7, 6), *branch(9)[1:]]) == 8)
    require(replay(0, [*branch(1), (1,), *branch(9), (9,)]) == 8)
    require(replay(0, [*branch(1), (9, 0, 1), (11, 10, 9), (13, 12, 11),
                       (15, 14, 10), (10, 9, 0), (9,)]) == 7)


def main():
    examples()
    require(len(EDGES) == 16 and len(CHILDREN) == 2)
    require(max(s.bit_count() for s in INDEPENDENT) == 10)
    print("jumps", len(JUMPS), "independent", len(INDEPENDENT))
    for inside in (True, False):
        for y in (0, 1):
            verify(y, inside)


if __name__ == "__main__":
    main()
