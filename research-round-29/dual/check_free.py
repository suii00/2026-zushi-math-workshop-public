"""Check the raw synchronization rules and generate the equality candidates."""
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
import audit_tree_rules as rules


def verify_rules(path):
    triples = rules.generate()
    singles = {(2*k+e, 2*i+l, 2*j+r) for k, i, j in triples
               for e, l, r in [(0, 1, 0), (0, 0, 1), (1, 1, 0)]}
    pairs = {38+k: tuple(map(rules.index, s.split(",")))
             for k, s in enumerate(rules.SAVE)}
    assert list(pairs.values()) == [(2, 5), (2, 14), (2, 29), (5, 8), (5, 10), (5, 11)]
    assert [rules.cost(w)//31 for w in rules.WORDS] == [
        0, 0, -1, 1, 0, 1, -1, 0, -1, 0, 2, 1, 0, 1, -1, 0, 0, 0, 2]

    def decode(a, b):
        if a < 38:
            assert 0 <= a <= b < 38
            return a, b
        assert b == -1
        return pairs[a]

    seen = set()
    counts = Counter()
    with open(path, encoding="ascii") as stream:
        for line in stream:
            kind, *data = line.split()
            if kind == "tables":
                break
            counts[kind] += 1
            args = tuple(map(int, data))
            if kind == "S":
                seen.add(args)
                continue
            assert kind == "P"
            k, a, b, c, d = args
            i, j = (k, k) if k < 38 else pairs[k]
            x, y = decode(a, b), decode(c, d)
            assert any((i, x[u], y[v]) in singles and (j, x[1-u], y[1-v]) in singles
                       for u, v in product((0, 1), repeat=2))
    assert len(triples) == 334 and seen == singles and counts == {"S": 1002, "P": 642}
    print("rules", len(triples), counts["S"], counts["P"], flush=True)


@cache
def rooted(n):
    def forest(left, first):
        if not left:
            yield ()
        for k in range(1, left+1):
            for t in rooted(k):
                if t >= first:
                    for tail in forest(left-k, t):
                        yield (t,)+tail
    return tuple(forest(n-1, ()))


def unrooted(n):
    # Root at a centroid. In case of a tie, order the two equal-size sides.
    branches = [(k, t) for k in range(1, n//2+1) for t in rooted(k)]

    def extend(left, start, chosen):
        if left == 0:
            k, big = chosen[-1]
            rest = tuple(sorted(t for _, t in chosen[:-1]))
            if 2*k < n or big <= rest:
                yield tuple(sorted(rest+(big,)))
        for j in range(start, len(branches)):
            part = branches[j]
            if part[0] > left:
                break
            yield from extend(left-part[0], j, chosen+(part,))
    yield from extend(n-1, 0, ())


@cache
def independent(t):
    children = [independent(c) for c in t]
    forced = int(not any(m for _, m in children))
    return forced+sum(a for a, _ in children), forced


def code(t):
    edges = []

    def link(x, children):
        for c in children:
            y = chr(ord("b")+len(edges))
            edges.append(x+y)
            link(y, c)
    link("a", t)
    return "".join(edges)


def direct(exe):
    boards = []
    totals = []
    for n in range(2, 19):
        generated = 0
        for t in unrooted(n):
            generated += 1
            a = independent(t)[0]
            if n <= 15 or a == 9:
                boards.append(f"{n} {a} {code(t)}\n")
        totals.append(generated)
    assert totals == [1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159,
                      7741, 19320, 48629, 123867]
    assert len(boards) == 28125
    report = subprocess.run([exe], input="".join(boards), check=True,
                            capture_output=True, text=True).stdout
    print(report, end="")
    assert report.splitlines() == [
        "5 3 2 abbcadde",
        "10 7 5 abbcbdaeefegahhihj",
        "10 6 4 abbccdaeeffgahhiij",
        "15 9 6 abbccddebffgghaiijjkklimmnno",
        "tested 28125",
    ]


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit("python3.12 -B check_free.py TABLES FINITE_FREE")
    verify_rules(sys.argv[1])
    direct(sys.argv[2])
