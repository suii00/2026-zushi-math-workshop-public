"""Boundary cases for EarThree.md.  Python 3.12+, no packages.

Only the old vertices named by jumps are stored.  Names in strings denote
old vertices, integers denote new vertices.  A fresh b may represent any
unnamed old vertex, including another neighbour witnessing a collision.
"""

from collections import Counter
from itertools import product


def profiles():
    # kind, old role of b, old pegs on named vertices
    yield "free", "b", ""
    yield "blocked", "b", "w"
    for kind, names, pegs in [
        ("zero", "z", "a"),
        ("one", "zt", "at"),
        ("detour", "ztw", "at"),
        ("detour_v", "ztwv", "atv"),
        ("forced", "zt", "at"),
    ]:
        for b in names:
            yield kind, b, pegs
        yield kind, "b", pegs
        yield kind, "b", pegs+"b"


def live(n, i):
    return (i < 2*(n//2) and i % 2 == 0) or (i == n and n % 2 == 1)


def check(kind, b, pegs, r):
    start = int("a" in pegs)
    path = ["a", *range(1, r+1), b]
    edges = {frozenset(e) for e in zip(path, path[1:])}
    # Only edges justified by the given branch.
    if start:
        edges.add(frozenset("az"))
    if kind == "blocked":
        edges.add(frozenset("wa"))
    if "t" in pegs:
        edges.add(frozenset("zt"))
    if kind.startswith("detour"):
        edges.add(frozenset("tw"))
    if "v" in pegs:
        edges.add(frozenset("wv"))
    old = set(pegs)
    board = old | set(range(1, r+1))
    cost = 0
    trace = []

    def jump(x, y, z):
        nonlocal cost
        assert len({x, y, z}) == 3
        assert frozenset({x, y}) in edges and frozenset({y, z}) in edges
        assert {x, y} <= board and z not in board
        board.difference_update({x, y})
        board.add(z)
        cost += 1
        trace.append((x, y, z))

    if start:
        jump(1, "a", "z")
        if kind.startswith("detour") and r >= 3:
            jump("z", "t", "w")
            if kind == "detour_v":
                jump("v", "w", "t")
        elif kind != "zero":
            jump("t", "z", "a")

    # Apply the postcondition of EdgeLoss.EarSweep.sweep directly.
    n = r-start
    assert path[start] not in board and set(path[start+1:-1]) <= board
    board.difference_update(path[start:-1])
    board.update(path[start+i] for i in range(n+1) if live(n, i))
    cost += n//2
    assert all(not (live(n, i) and live(n, i+1)) for i in range(n))

    if not start and r >= 2 and kind == "blocked":
        jump("w", "a", 1)
        if r >= 4:
            jump(1, 2, 3)
        if r >= 6:
            jump(4, 3, 2)
    if start and r >= 3 and "a" in board:
        if kind == "one":
            jump(1, "a", "z")
        else:
            assert kind == "forced"
            jump("a", 1, 2)
            if r >= 5:
                jump(3, 2, 1)
    # Use the parity test in the proof.  For r=2 this includes a possible
    # reoccupation of b=z, irrespective of b's state in the initial set.
    if start and r % 2 == 0 and b in board:
        jump(b, r, r-1)
        if r == 2 and "a" in board:
            jump("a", 1, 2)
        elif r == 4 and kind == "forced":
            jump(2, 3, 4)

    assert not any(e <= board for e in edges)
    # I is independent.  For any newly occupied old vertex x the branch
    # guarantees that every old occupied neighbour of x was in the named
    # set below; none can remain. This also covers unnamed old vertices.
    current = {v for v in board if isinstance(v, str)}
    extra = current-old
    if extra:
        safe = {"free": ("a", ""), "zero": ("z", "a"),
                "one": ("z", "at"), "detour": ("w", "at")}
        x, removed = safe[kind]
        assert extra == {x} and not set(removed) & current

    # Both old endpoints occupied and a forced start imply, by the choice
    # of orientation, that both are compulsory. The two-point loss of
    # compatibility is only counted as ONE unit of independence.
    forced_a = kind == "forced"
    forced_b = forced_a and b in old
    gain = max((r+1-i-j)//2 - int(forced_a and not i or forced_b and not j)
               for i, j in product(range(2), repeat=2))
    gap = cost + gain - r
    assert gap <= (2 if r == 1 else 3)
    if cost > r//2+3:
        assert forced_a and (r % 2 or forced_b)

    # The finite representatives 10, 11 stand for all larger lengths of
    # the same parity. The retained sets include both interface vertices.
    if r >= 10:
        def tag(x):
            if isinstance(x, str):
                return x
            assert x <= 4 or x >= r-2
            return x if x <= 4 else x-r-1
        local = tuple(tuple(map(tag, row)) for row in trace)
        kept = tuple(path[i] in board for i in (*range(6), *range(r-3, r+2)))
        for i in range(5, r-2):
            assert (path[i] in board) == live(n, i-start)
        return gap, current, kept, local
    return gap, current, (), ()


def main():
    cases = Counter()
    maxima = []
    for r in range(1, 12):
        peak = 0
        for row in profiles():
            out = check(*row, r)
            peak = max(peak, out[0])
            cases[row[0]] += 1
            if r >= 10:
                assert check(*row, r+2) == out
        maxima.append(peak)
    print("profiles", len(list(profiles())), "cases", sum(cases.values()))
    print("by branch", *cases.values())
    print("maxima", *maxima)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
