"""問題13。隣り合う接点と同じ接点での置換を、局所盤と全盤で照合。"""

from functools import cache
from itertools import combinations, product

from check_insertions import connected, original


def replay(edges, start, end, moves, expected):
    vertices = set("".join(edges))
    steps = [(a, b, c) for a, b, c in product(vertices, repeat=3)
             if a != c and (a+b in edges or b+a in edges)
             and (b+c in edges or c+b in edges)]
    outside = vertices - set("tbcu")
    initial = frozenset(vertices - set(start))

    def move(state, a, b, c):
        assert (a, b, c) in steps
        assert a in state and b in state and c not in state
        return (state - {a, b}) | {c}

    def score(state):
        if outside - state != set(end):
            return -1
        if any(set(pair) <= state for pair in ("bt", "cu")):
            return -1
        return len(state & set("tu"))

    pegs = initial
    for word in moves.split():
        pegs = move(pegs, *word)
    assert score(pegs) == expected

    @cache
    def best(state):
        answer = score(state)
        for a, b, c in steps:
            if a in state and b in state and c not in state:
                answer = max(answer, best(move(state, a, b, c)))
        return answer

    assert best(initial) == expected


def local():
    n = 0
    edges = ["tb", "bp", "pq", "qc", "cu"]
    for edge, hole, moves, gain in [
        ("pz", "z", "qpz tbp zpq cqr", 1),
        ("pz", "", "cqr zpq tbp qpz", 1),
        ("qz", "z", "cqz bpq zqr", 2),
        ("qz", "", "zqr bpq cqz", 2),
    ]:
        replay(edges + ["qr", edge], "r"+hole, "pq"+hole, moves, gain)
        n += 1
    for edge, start, end, moves, gain in [
        ("qc", "t", "q", "pbt cqp", 2),
        ("qc", "tb", "p", "qpb ucq", 0),
        ("qc", "b", "pq", "qpb tbp ucq qpb", 0),
        ("qc", "bp", "q", "cqp", 2),
        ("pc", "t", "pq", "pbt ucp qpc", 1),
        ("pc", "tb", "p", "cpb", 1),
        ("pc", "b", "p", "qpb ucp bpq", 1),
        ("pc", "bp", "pq", "ucp qpc", 1),
    ]:
        replay(["tb", "bp", "pq", "cu", edge], start, end, moves, gain)
        n += 1
    return n


def small():
    boards = roots = 0
    for n in (3, 4, 5):
        all_edges = list(combinations(range(n), 2))
        for flags in product(range(2), repeat=len(all_edges)):
            core = [e for e, use in zip(all_edges, flags) if use]
            if not connected(n, core):
                continue
            degree = min(sum(x in e for e in core) for x in range(n))
            if degree < 2:
                continue
            alpha = max(mask.bit_count() for mask in range(1 << n)
                        if all(not (mask >> a & mask >> b & 1) for a, b in core))
            for p, q in core:
                b, c, t, u = range(n, n+4)
                base = core + [(p, b), (q, c), (b, t), (c, u)]
                for extra in [[], [(c, b), (b, u), (c, t)]]:
                    original(n+4, base + extra, alpha+2)
                    boards += 1
                    roots += n+4
    return boards, roots


if __name__ == "__main__":
    print("local", local())
    print("boards and roots", *small())
