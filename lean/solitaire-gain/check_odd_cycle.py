"""A closed set of symbolic positions for odd cycles. Run with Python 3.12."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import re

from check_example import jumps, successors

# A B X Y T W p1 p2 p3 p4 p5, then the interior of the long path from A to B.
FIXED = 11
EDGES = [(0, 2), (2, 3), (3, 1), (1, 4), (4, 5),
         (0, 6), (6, 7), (7, 8), (8, 9), (9, 10)]


def fixed(pegs):
    return "".join("1" if v in pegs else "0" for v in range(FIXED))


def starts():
    for x, t in product((2, 3), (4, 5)):
        yield fixed({0, 1, x, t, 7, 9}) + "0101*0"
    for u in range(3):
        yield fixed({0, 3, 4, 7, 9}) + "01"*u + "*1*" + "01"*(2-u)


@cache
def paths(n):
    graph = [[] for _ in range(n)]
    chain = [0, *range(FIXED, n), 1]
    for a, b in EDGES + list(zip(chain, chain[1:])):
        graph[a].append(b)
        graph[b].append(a)
    return [(a, b, c) for b, adjacent in enumerate(graph)
            for a, c in permutations(adjacent, 2)]


def transitions(s, *, fixed_size=FIXED, graph_paths=paths):
    def shorten(word):
        # In the variable interior, 00 stands for two or more consecutive holes.
        return word[:fixed_size] + re.sub("00+", "00", word[fixed_size:])

    pieces = s.split("*")
    # A zero-length alternating interval can be deleted before making a jump.
    for i in range(len(pieces)-1):
        yield shorten("*".join(pieces[:i] + [pieces[i]+pieces[i+1]] + pieces[i+2:]))
    # A nonempty interval (01)* can be used only at one of its ends.
    for choices in product(("*", "01*", "*01"), repeat=len(pieces)-1):
        w = pieces[0]
        exposed = []
        for token, part in zip(choices, pieces[1:]):
            if token != "*":
                i = len(w) + token.index("0")
                exposed.append((i, i+1))
            w += token + part
        # A remaining '*' cannot be one of the three vertices in a jump.
        for a, b, c in graph_paths(len(w)):
            if (w[a], w[b], w[c]) != ("1", "1", "0"):
                continue
            if any(a not in pair and b not in pair and c not in pair for pair in exposed):
                continue
            out = list(w)
            out[a] = out[b] = "0"
            out[c] = "1"
            v = "".join(out)
            yield shorten(v)
            # At a long gap the landing can leave one hole or at least two.
            if c >= fixed_size and w[c:c+2] == "00":
                yield shorten(v[:c+1] + "0" + v[c+1:])
            if c > fixed_size and w[c-1:c+1] == "00":
                yield shorten(v[:c] + "0" + v[c:])


def closure():
    todo = set(starts())
    visited = set()
    while todo:
        s = todo.pop()
        if s in visited:
            continue
        assert s.count("1") >= 2
        visited.add(s)
        todo.update(set(transitions(s)) - visited)
    assert all(set(transitions(s)) <= visited for s in visited)
    print("closure", len(visited), sorted(Counter(s.count("1") for s in visited).items()))
    assert len(visited) == 799
    return visited


# Independent finite checks. Here each variable interval is expanded directly.
@cache
def expand(text, size):
    if not text:
        return {""} if size == 0 else set()
    if size < 0:
        return set()
    if text.startswith("*"):
        return {"01"*t + suffix for t in range(size//2 + 1)
                for suffix in expand(text[1:], size-2*t)}
    if text.startswith("00"):
        return {"0"*t + suffix for t in range(2, size+1)
                for suffix in expand(text[2:], size-t)}
    return {text[0] + suffix for suffix in expand(text[1:], size-1)}


def concrete(states, size):
    return {frozenset(i for i, ch in enumerate(s[:FIXED]+tail) if ch == "1")
            for s in states for tail in expand(s[FIXED:], size)}


def verify(states, k):
    n = k+7
    # Number the cycle in cyclic order, then the two attached paths.
    edges = [(i, (i+1) % k) for i in range(k)]
    edges += [(1, k), (k-2, k+5), (k+5, k+6)]
    edges += [(i, i+1) for i in range(k, k+4)]
    order = [1, k-2, 0, k-1, k+5, k+6, *range(k, k+5), *range(2, k-2)]
    assert sorted(order) == list(range(n))
    idx = {v: i for i, v in enumerate(order)}
    oriented = jumps([(idx[a], idx[b]) for a, b in edges])
    actual = set()
    for subset in combinations(range(n), k//2 + 4):
        chosen = set(subset)
        if all(a not in chosen or b not in chosen for a, b in edges):
            actual.add(frozenset(idx[v] for v in range(n) if v not in chosen))
    assert actual == concrete(starts(), k-4)
    all_states = concrete(states, k-4)
    assert actual <= all_states
    assert all(len(p) >= 2 and successors(oriented, p) <= all_states for p in all_states)
    print("check", k, len(actual), len(all_states))


if __name__ == "__main__":
    closed = closure()
    for length in (9, 11, 13, 15):
        verify(closed, length)
