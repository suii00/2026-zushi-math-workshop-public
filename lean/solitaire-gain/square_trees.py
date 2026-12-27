"""Enumerate unordered rooted trees. Check DU and UD separately up to 8 vertices."""
from functools import cache
from itertools import permutations
import sys


@cache
def trees(n):
    def build(k, children):
        if k == 0:
            yield "(" + "".join(children) + ")"
        for size in range(1, k+1):
            for child in trees(size):
                if not children or child >= children[-1]:
                    yield from build(k-size, children+[child])

    return tuple(build(n-1, []))


def audit(code):
    adj = []
    path = []
    for c in code:
        if c == "(":
            v = len(adj)
            adj.append(set())
            if path:
                adj[path[-1]].add(v)
                adj[v].add(path[-1])
            path.append(v)
        else:
            path.pop()
    triples = [(a, b, c) for b, ns in enumerate(adj) for a, c in permutations(ns, 2)]

    def reachable(start, word):
        todo = [(start, word)]
        seen = set()
        ends = set()
        while todo:
            s, w = todo.pop()
            if (s, w) in seen:
                continue
            seen.add((s, w))
            if not w:
                ends.add(s)
            elif 0 in s:
                if w[0] == "D":
                    todo.append((s-{0}, w[1:]))
                else:
                    todo.extend((s-{0, u}, w[1:]) for u in adj[0] & s)
            todo.extend((s ^ {a, b, c}, w) for a, b, c in triples
                        if a in s and b in s and c not in s)
        return ends

    total = 0
    for mask in range(1 << len(adj)):
        s = frozenset(v for v in range(len(adj)) if mask >> v & 1)
        du = reachable(s, "DU")
        ud = reachable(s, "UD")
        assert du == ud
        total += len(du)
    return total


def refill(code):
    children = []
    stack = []
    for c in code:
        if c == "(":
            if stack:
                children[stack[-1]].append(len(children))
            stack.append(len(children))
            children.append([])
        else:
            stack.pop()
    hub = 0
    while len(children[hub]) == 1:
        hub = children[hub][0]
    fork = any(children[j] for j in children[hub])
    # Start full except for the root and one child. Test ordinary jumps only.
    ns = [set(kids) for kids in children]
    for i, kids in enumerate(children):
        for j in kids:
            ns[j].add(i)
    moves = [(1 << a | 1 << b, 1 << c) for b, s in enumerate(ns)
             for a, c in permutations(s, 2)]

    @cache
    def possible(m):
        return bool(m & 1) or any(possible(m ^ p ^ q) for p, q in moves
                                  if m & (p | q) == p)

    found = any(possible((1 << len(ns))-2-(1 << i)) for i in children[0])
    assert found == fork
    return found


def main():
    assert sys.argv[1:] in ([], ["--audit"])
    for n in range(1, 14):
        codes = trees(n)
        assert len(set(codes)) == len(codes)
        if sys.argv[1:]:
            if n <= 8:
                print(n, len(codes), sum(audit(t) for t in codes))
            print('refill', n, sum(refill(t) for t in codes))
        else:
            for t in codes:
                print(t)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
