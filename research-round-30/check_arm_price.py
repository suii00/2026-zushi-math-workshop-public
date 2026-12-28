"""Verify the five-vertex potential and the three labelled constructions."""

from collections import defaultdict

ARM = ((0, 1), (1, 2), (1, 3), (2, 4))
POTENTIAL = (
    -1, 0, 0, 2, -1, 0, 1, 2,
    -1, 0, 1, 2, -1, 0, 1, 2,
    -1, 0, 0, 2, 3, 5, 2, 3,
    -1, 0, 1, 2, 4, 5, 3, 7,
)


def local_certificate():
    neighbors = defaultdict(set)
    for i, j in ARM:
        neighbors[i].add(j)
        neighbors[j].add(i)
    rules = [(0, 1, -1), (1, 0, 4), (3, 0, 3), (1, 2, 3)]
    for v in neighbors:
        for u in neighbors[v]:
            for w in neighbors[v] - {u}:
                rules.append(((1 << u) | (1 << v), 1 << w, 3))
    moves = []
    terminal = set()
    for b in range(32):
        if all(not (b >> i & 1 and b >> j & 1) for i, j in ARM):
            terminal.add(b)
            assert POTENTIAL[b] <= 0
        for take, put, weight in rules:
            if b & (take | put) == take:
                target = b ^ take ^ put
                moves.append((b, target, weight))
                assert POTENTIAL[b] <= weight + POTENTIAL[target]
    assert POTENTIAL[31] == 7
    # Reconstruct the array independently by allowing one more step per pass.
    d = [0 if b in terminal else float("inf") for b in range(32)]
    for _ in range(31):
        previous = d.copy()
        for b, target, weight in moves:
            d[b] = min(d[b], weight + previous[target])
    assert tuple(d) == POTENTIAL
    print("states", len(d), "moves", len(moves), "terminal", len(terminal),
          "full", d[31])


def play(s, budget):
    # Centre 0, vertex i of arm j encoded as 1 + 5*j + i.
    full = set(range(1 + 5 * s))
    occupied = full.copy()
    edge = set()
    for j in range(s):
        root = 1 + 5 * j
        edge.add((0, root))
        edge.update((root + u, root + v) for u, v in ARM)
    edge |= {(v, u) for u, v in edge}
    jumps = crossings = 0

    def jump(u, v, w):
        nonlocal jumps, crossings
        assert u != w and (u, v) in edge and (v, w) in edge
        assert u in occupied and v in occupied and w not in occupied
        occupied.difference_update((u, v))
        occupied.add(w)
        jumps += 1
        crossings += int(v == 0)

    h = min(budget, 2 * s // 3)
    triples, pairs = divmod(h, 2)
    singles = s - 3 * triples - 2 * pairs
    assert singles >= 0
    first = 1
    for size in [3] * triples + [2] * pairs + [1] * singles:
        occupied.discard(0)
        a = first
        jump(a + 1, a, 0)
        if size >= 2:
            jump(a + 5, 0, a)
        jump(a + 4, a + 2, a + 1)
        if size == 3:
            jump(a + 1, a, 0)
            jump(a + 10, 0, a)
        else:
            jump(a + 3, a + 1, a + 2)
        for j in range(1, size):
            b = first + 5 * j
            jump(b + 2, b + 1, b)
        first += size * 5
    occupied.discard(0)
    assert first == 1 + 5 * s
    assert all(u not in occupied or v not in occupied for u, v in edge)
    assert crossings == h <= budget
    assert jumps == max((7 * s + 2) // 3, 3 * s - budget)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    local_certificate()
    count = 0
    for arms in range(1, 31):
        for limit in range(arms + 1):
            play(arms, limit)
            count += 1
    print("plays", count)
