"""Obtain each exterior price by enumerating actual directed paths."""

from collections import Counter, deque
from itertools import chain, permutations
from pathlib import Path
import re

from check_move_to_leaf import numbers
from check_rank_four_all_small import examples
from check_rank_three_small import WORDS, exact, graphs


def prices(name):
    # a,b are symbolic vertices of the inner board. b is its root.
    # The other vertices are real exterior vertices.
    edges = {
        "direct": ["xp", "pb"],
        "first": ["xp", "pb", "qb"],
        "leaf_site": ["xp", "py", "yq", "yb"],
        "second": ["xp", "py", "yz", "yq", "yb"],
        "extra": ["xp", "py", "yz", "yq", "yb"],
    }[name]
    exterior = frozenset("".join(edges)) - {"b"}
    plus = 1 if name in ("direct", "first") else 2
    graph = {v: set() for v in exterior | set("ab")}
    for v, u in edges+["ab"]:
        graph[v].add(u)
        graph[u].add(v)
    # Enumerate actual jumps first, classify the projection afterwards.
    moves = [("", set(), {"x"}, 0), ("", {"x"}, set(), 1),
             ("", {"x", "p"}, set(), 1), ("", {"x"}, {"p"}, 1)]
    for v, neighbors in graph.items():
        for u, w in permutations(neighbors, 2):
            take, put = {u, v}, {w}
            effect = ("".join(sorted(take-exterior)), "".join(put-exterior))
            tag = {("", ""): "", ("b", ""): "D", ("", "b"): "C",
                   ("ab", ""): "U", ("b", "a"): "L"}[effect]
            moves.append((tag, take & exterior, put & exterior, 1))

    def solve(word, vacant):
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
        best = 1000
        for (state, i), d in dist.items():
            if i != len(word) or "p" in state or "z" in state:
                continue
            if name == "first" and "q" in state:
                continue
            if any(set(edge) <= state for edge in edges):
                continue
            if not vacant and graph["b"] & state:
                continue
            if "q" in state:
                d += 1 if vacant and name != "extra" else 2
            if "y" in state and name == "extra":
                d += 2
            best = min(best, d)
        return best

    for w in WORDS:
        for vacant in (False, True):
            cost = solve(w, vacant)
            if name == "first":
                cost = min(cost, solve("DC"+w, vacant))
            # A true jump is paid once, whether or not its projection was C.
            internal = -len(w)+2*w.count("C")+w.count("L")-w.count("U")
            k = len(exterior)
            yield k+5*(k-plus-cost-internal)


def verify_prices():
    source = Path(__file__).with_name("check_inner_contact.cpp").read_text()
    for name in ("direct", "first", "leaf_site", "second", "extra"):
        pattern = rf"constexpr Costs {name}=(twice\()?\{{([^}}]*)\}}"
        code = re.search(pattern, source)
        assert code
        vector = tuple(int(a) for a in code[2].split(",")
                       for _ in range(2 if code[1] else 1))
        other = tuple(prices(name))
        assert vector == other, (name, vector, other)
        print("prices", name, len(other), min(other), max(other))


def small():
    counts = Counter()
    for n, edges in chain(graphs(7), examples(7)):
        for y, (t, _) in enumerate(exact(n, edges)):
            if not t or sum(y in pair for pair in edges) < 2:
                continue
            full = list(edges)+[(n, y), (n+1, n)]
            alpha, m, d = numbers(n+2, full, n+1, empty=1 << n)
            assert 5*d <= n+2 and d == m+alpha-n-2
            counts[len(edges)-n+1] += 1
    print("mandatory nonleaves", sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    verify_prices()
    small()
