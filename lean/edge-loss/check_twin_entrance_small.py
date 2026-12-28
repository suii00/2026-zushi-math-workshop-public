"""Exterior costs by direct jumps, then full small boards without any cut."""

from collections import Counter, deque
from itertools import chain, permutations
from pathlib import Path
import re

from check_move_to_leaf import numbers
from check_rank_four_all_small import examples
from check_rank_three_small import WORDS, graphs


def prices(edges, extra, penalty):
    # b is the entry vertex, a the symbolic neighbour used by an inner U or L.
    exterior = frozenset("".join(edges))-{"b"}
    graph = {v: set() for v in exterior | set("ab")}
    for v, u in edges+["ab"]:
        graph[v].add(u)
        graph[u].add(v)
    moves = [("", set(), {"x"}, 0), ("", {"x"}, set(), 1),
             ("", {"x", "p"}, set(), 1), ("", {"x"}, {"p"}, 1)]
    for v, neighbors in graph.items():
        for u, w in permutations(neighbors, 2):
            take, put = {u, v}, {w}
            effect = ("".join(sorted(take-exterior)), "".join(put-exterior))
            tag = {("", ""): "", ("b", ""): "D", ("", "b"): "C",
                   ("ab", ""): "U", ("b", "a"): "L"}[effect]
            moves.append((tag, take & exterior, put & exterior, 1))

    def solve(word):
        dist = {(exterior, 0): 0}
        todo = deque(dist)
        while todo:
            state, i = todo.popleft()
            for op, take, put, cost in moves:
                if op and (i == len(word) or op != word[i]):
                    continue
                if take <= state and not state & put:
                    key = (state-take | put, i+bool(op))
                    d = dist[state, i]+cost
                    if d < dist.get(key, 1000):
                        dist[key] = d
                        (todo.append if cost else todo.appendleft)(key)
        for vacant in (False, True):
            best = 1000
            for (state, i), d in dist.items():
                if i != len(word) or any(set(edge) <= state for edge in edges):
                    continue
                if not vacant and graph["b"] & state:
                    continue
                charge = penalty(state, vacant)
                if charge is not None:
                    best = min(best, d+charge)
            assert best < 1000
            yield best

    k = len(exterior)
    for word in WORDS:
        inside = -len(word)+2*word.count("C")+word.count("L")-word.count("U")
        for cost in solve(word):
            yield k+5*(k-extra-cost-inside)


def compare(source, name, values):
    match = re.search(rf"constexpr Credits {name}=\{{([^}}]*)\}}", source)
    assert match
    expected = tuple(map(int, match[1].split(",")))
    found = tuple(values)
    assert expected == found, (name, expected, found)
    print("prices", name, len(found), min(found), max(found))


def small():
    counts = Counter()
    for n, edges in chain(graphs(6), examples(6)):
        k = 6-(len(edges)-n+1)
        if not 2 <= k <= 4:
            continue
        p, x = n+k, n+k+1
        for c in range(n):
            full = list(edges)+[(x, p)]+[(i, j) for i in range(n, p) for j in (c, p)]
            alpha, m, d = numbers(x+1, full, x, empty=(1 << p if k > 2 else 0))
            assert 5*d <= x+1 and d == m+alpha-x-1
            counts[k] += 1
    print("contacts", sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    source = Path(__file__).with_name("twin_entrance.hpp").read_text()
    square = "xp py pq yb qb".split()
    compare(source, "open_square", prices(square, 3, lambda s, v: 0))
    compare(source, "empty_square", prices(square, 3, lambda s, v: None if "p" in s else 0))
    small()
