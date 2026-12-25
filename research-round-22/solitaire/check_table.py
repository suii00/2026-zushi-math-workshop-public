"""Replay the actual table in Section 3 and check coverage up to relabelling."""
from itertools import permutations, product
from pathlib import Path


def rows():
    source = Path(__file__).with_name("fixed-hole.tex").read_text()
    table = source.split(r"Edges & Plays up to symmetry & Survivors\\", 1)[1]
    edges = None
    for row in table.split(r"\bottomrule", 1)[0].split(r"\\"):
        if "&" not in row:
            continue
        row = row.replace(r"\midrule", "").replace("$", "").replace(" ", "")
        board, plays, results = row.replace("\n", "").split("&")
        if board:
            edges = frozenset(board.split(","))
        for play, result in zip(plays.split(r"\quad"), results.split(","), strict=True):
            hole, jumps = play.split(r"\colon")
            yield edges, hole, jumps.split(","), result


def replay(edges, hole, jumps, result):
    pegs = set("".join(edges)) - {hole}
    if result == "-":
        assert jumps == [r"\text{--}"]
        return
    for a, b, c in jumps:
        assert len({a, b, c}) == 3 and {a, b} <= pegs and c not in pegs
        assert (a+b in edges or b+a in edges) and (b+c in edges or c+b in edges)
        pegs = pegs - {a, b} | {c}
    assert "".join(sorted(pegs)) == result and len(pegs) >= 2
    assert not any(set(e) <= pegs for e in edges)


def coverage(n, cases):
    left, right = "123", "456"[:n-3]
    vertices = left + right
    edges = {a + b for a in left for b in right}
    maps = list(product(permutations(left), permutations(right)))
    if n == 6:
        maps += [(b, a) for a, b in maps]
    # Relabel each row. Allow extra edges only if its terminal set stays independent.
    covered = {}
    for base, h, _, result in cases:
        if len(set("".join(base))) != n:
            continue
        for a, b in maps:
            trans = str.maketrans(vertices, "".join(a+b))
            required = frozenset("".join(sorted(e.translate(trans))) for e in base)
            pegs = set(result.translate(trans))
            extra = [] if result == "-" else [e for e in edges - required if not set(e) <= pegs]
            for bits in product((0, 1), repeat=len(extra)):
                graph = required.union(e for e, bit in zip(extra, bits) if bit)
                key = graph, h.translate(trans)
                assert covered.setdefault(key, result == "-") == (result == "-")

    tests = 0
    for bits in product((0, 1), repeat=len(edges)):
        graph = frozenset(e for e, bit in zip(edges, bits) if bit)
        reached = {"1"}
        for _ in vertices:
            for e in graph:
                if set(e) & reached:
                    reached.update(e)
        if len(reached) < n:
            continue
        for h in vertices:
            tests += 1
            adj = {v: {w for w in vertices if v+w in graph or w+v in graph}
                   for v in vertices}
            bad = (sorted(map(len, adj.values())) in ([1, 1, 1, 2, 3], [1, 1, 2, 2, 2, 2])
                   and len(adj[h]) == 2 and any(len(adj[i]) == 1 for i in adj[h]))
            assert covered[graph, h] == bad
    assert len(covered) == tests
    return tests, sum(covered.values())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cases = list(rows())
    for case in cases:
        replay(*case)
    print("entries, dashes", len(cases), sum(row[-1] == "-" for row in cases))
    for size in (5, 6):
        print("order, positions, exceptional", size, *coverage(size, cases))
