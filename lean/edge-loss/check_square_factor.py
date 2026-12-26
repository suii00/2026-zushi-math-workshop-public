"""Local verification for a spanning factor of five-vertex squares."""

from collections import deque

FULL_TARGET = 0b01101
BASE = ("", "D", "U", "UC")
EDGES = [(0, 1), (1, 2), (1, 3), (2, 4), (3, 4)]
DIRECTED = EDGES + [(b, a) for a, b in EDGES]


def moves(root, contacts):
    # Occupied bits, needed holes, residual cost, indexed letters.
    # Index 0 is the outside. Each active child has its own word.
    for i, j in DIRECTED:
        for h, k in DIRECTED:
            if j == h and i != k:
                yield (1 << i) | (1 << j), 1 << k, 1, ()
    x = 1 << root
    yield 0, x, 0, ((0, "C"),)
    yield x, 0, 1, ((0, "D"),)
    for u, v in DIRECTED:
        if u == root:
            yield x | (1 << v), 0, 1, ((0, "U"),)
    for i, a in enumerate(contacts, 1):
        b = 1 << a
        yield 0, b, 0, ((i, "U"),)
        for u, v in DIRECTED:
            if u == a:
                yield b, 1 << v, 0, ((i, "D"),)
                yield b | (1 << v), 0, 1, ((i, "C"),)
        if root == a:
            yield b, 0, 0, ((0, "U"), (i, "D"))
        for j, h in enumerate(contacts, 1):
            if j != i and a == h:
                yield b, 0, 0, ((i, "D"), (j, "C"))


def schedules(root, contacts, need, bonuses, target=FULL_TARGET):
    start = (31, need, ("",) * (1 + len(contacts)))
    cost = {start: 0}
    todo = deque([start])
    rules = list(moves(root, contacts))
    out = {w: -100 for w in BASE[1:]}
    while todo:
        state = todo.popleft()
        mask, unvisited, words = state
        if not unvisited and not mask & ~target and all(words):
            gain = sum(w in b for w, b in zip(words[1:], bonuses))
            w = words[0]
            out[w] = max(out[w], 6 - target.bit_count() - cost[state] + gain)
        for take, fill, price, labels in rules:
            if mask & take != take or mask & fill:
                continue
            nxt = list(words)
            for i, letter in labels:
                nxt[i] += letter
                if nxt[i] not in BASE:
                    break
            else:
                new = mask ^ take ^ fill, unvisited & ~take, tuple(nxt)
                total = cost[state] + price
                if new not in cost or cost[new] > total:
                    cost[new] = total
                    todo.append(new)
    return out


def proves(root, odd, even, target):
    choices = [-1] + [i for i in range(5) if even >> i & 1]
    for extra in choices:
        contacts = [i for i in range(5) if odd >> i & 1]
        if extra != -1:
            contacts += [extra, extra]
        bonuses = [{"U"} if target >> i & 1 else set() for i in contacts]
        row = schedules(root, contacts, even, bonuses, target)
        if min(row.values()) < 0:
            continue
        if (root or target != FULL_TARGET) and row["U"] < 1:
            continue
        if (odd or even) and max(row.values()) < 1:
            continue
        return int(extra != -1)
    raise AssertionError((root, odd, even))


def audit_pairs():
    """Solve every oriented pair from scratch, including moves outside BASE."""
    from check_fixed_dfs import distances
    from itertools import product

    goals = (13, 5, 9)
    count = 0
    for p, a, b in product(range(5), repeat=3):
        def rename(i):
            return p if i == 0 else 0 if i == p else i

        edges = EDGES + [(i + 5, j + 5) for i, j in EDGES] + [(a, b + 5)]
        cost = distances(10, [(rename(i), rename(j)) for i, j in edges])
        for left, right in product(goals, repeat=2):
            if (left >> a) & (right >> b) & 1:
                continue
            mask = left | (right << 5)
            target = sum(1 << rename(i) for i in range(10) if (mask >> i) & 1)
            best = min(d for j, d in enumerate(cost) if j & ~target == 0)
            assert best <= 11 - target.bit_count()
            count += 1
    assert count == 880
    print("strict pair tests", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for goal in (0b01101, 0b00101, 0b01001):
        for p in range(5):
            used = [proves(p, odd, even, goal)
                    for odd in range(32) for even in range(32)
                    if not odd & even and not even & ~goal]
            print("target", goal, "root", p, "checks", len(used),
                  "extra pair", sum(used))

    # For root 0 and only positive even multiplicities at vertices 1 and 4.
    saved = schedules(0, [1, 1], 0, [set(), set()])
    assert min(saved.values()) >= 0 and saved["D"] > 0
    for w in BASE[1:]:
        row = schedules(0, [4, 4], 0, [{w}, set()])
        assert min(row.values()) >= 0 and max(row.values()) > 0
    print("pair at 1 and three propagations at 4 passed")
    audit_pairs()
