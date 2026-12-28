"""FreeLower.md. Raw jump projections and symmetry classes, separate from C++."""
from collections import deque
from functools import cache
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from audit_tree_lower import ARM, STEM, EMPTY, E_PRICE, CHANGE, advance, required

HOLE = 2


def paths(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    for b, nbr in enumerate(adj):
        for a, c in permutations(nbr, 2):
            yield {a, b}, {c}


def exceptional(n, edges, beta):
    # E starts at beta-2(n-1). Use the actual changes in the peg count.
    steps = [(a, b, "") for a, b in paths(n, edges)]
    steps.extend([(set(), {0}, "C"), ({0}, set(), "D"),
                  ({0, 1}, set(), "U"), ({0}, {1}, "L")])
    full = frozenset(range(n))
    states = {(full-{i}, False): beta-2*(n-1) for i in full}
    todo = list(states)
    while todo:
        s, open_ = todo.pop()
        for a, b, op in steps:
            if not a <= s or b & s or (not open_ and op in ("D", "U")):
                continue
            r = (s-a) | b
            e = states[s, open_] + E_PRICE[op]+2*(len(s)-len(r))
            key = r, open_ or bool(op)
            if e < states.get(key, 1000):
                todo.append(key)
                states[key] = e
    best = min(v for (s, opened), v in states.items() if opened and
               not any(a in s and b in s for a, b in edges))
    assert best == 1
    print("arm", n, len(states), best)


def automaton(kind):
    pool = [EMPTY]
    steps = {}
    for i, state in enumerate(pool):
        for op in "CDUL":
            if kind == HOLE:
                now = None if i == 0 and op in "DU" else (
                    "*", state[1] ^ int(op in "DU"), False, False)
            else:
                now = advance(state, op, kind)
            if now is not None and now not in pool:
                pool.append(now)
            steps[i, op] = pool.index(now) if now is not None else -1
    bounds = {}
    for j, state in enumerate(pool[1:], start=1):
        for full in (0, 1):
            bounds[j, full] = 1+state[1] if kind == HOLE else min(
                required(state, kind, p) for p in range(2-full))
    return steps, bounds


def project(n, edges, children):
    pairs = [(n+2*i, n+2*i+1) for i in range(len(children))]
    links = [(v, a) for (v, _), (a, _) in zip(children, pairs)]
    inside = set(range(n))
    for take, put in paths(n+2*len(pairs), edges+pairs+links):
        ops = []
        for i, e in enumerate(pairs):
            key = tuple(int(t in put)-int(t in take) for t in e)
            if label := CHANGE[key]:
                ops.append((i, label))
        cost = len(take & inside)-len(put & inside)-sum(E_PRICE[c] for _, c in ops)
        assert cost >= 0
        yield (sum(1 << i for i in take & inside), sum(1 << j for j in put & inside),
               tuple(ops), cost)


def check(label, n, edges, children, holes, b, extra=0):
    # Children with identical type and joint are interchangeable.
    groups = [tuple(i for i, t in enumerate(children) if t == c) for c in set(children)]
    tables = [automaton(k) for _, k in children]
    width = n-extra

    def compress(mask):
        ones = (mask >> width).bit_count()
        return (mask & ((1 << width)-1)) | (((1 << ones)-1) << width)

    @cache
    def change(indices, ops):
        out = list(indices)
        for i, c in ops:
            out[i] = tables[i][0][indices[i], c]
            if out[i] < 0:
                return None
        for g in groups:
            if len(g) > 1:
                for i, val in zip(g, sorted(out[j] for j in g)):
                    out[i] = val
        return tuple(out)

    arcs = list(project(n, edges, children))
    transitions = {}
    for m in range(1 << n):
        if m == compress(m):
            transitions[m] = set((compress(m ^ a ^ c), op, cost)
                                 for a, c, op, cost in arcs if m & a == a and not m & c)
    start_count = n-int(bool(holes))
    # Anything above this limit already satisfies b - 2*n + cost >= 3.
    limit = 2*n+2-b
    layers = [deque() for _ in range(limit+1)]
    full = (1 << n)-1
    pending = (0,)*len(children)
    for i in holes or [-1]:
        mask = full if i < 0 else full ^ (1 << i)
        layers[0].append((compress(mask), pending))
    seen = set()
    least = 10000
    for cost, todo in enumerate(layers):
        while todo:
            state = todo.popleft()
            if state in seen:
                continue
            seen.add(state)
            m, q = state
            if all(q) and all(not (m >> i & m >> j & 1) for i, j in edges):
                value = b-start_count-m.bit_count()+cost
                for i, (v, _) in enumerate(children):
                    value += tables[i][1][q[i], (m >> v) & 1]
                least = min(least, value)
            for m1, ops, c in transitions[m]:
                if cost+c > limit:
                    continue
                if (q1 := change(q, ops)) is not None and (m1, q1) not in seen:
                    layers[cost+c].append((m1, q1))
    change.cache_clear()
    assert least >= 3
    print(label, len(seen), least, flush=True)


def main():
    exceptional(3, [(0, 1), (1, 2)], 3)
    exceptional(8, [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (5, 6), (6, 7)], 7)
    check("centre", 1, [], [(0, STEM)]*3, [0], 0)
    check("link", 6, [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)],
          [(0, STEM)]*2+[(4, STEM)]*2, [1, 2, 3, 5], 3)
    for t in range(6):
        edges = [(0, 1), (1, 2)]+[(2, i+3) for i in range(t)]
        kids = [(0, STEM)]*2+[(2, ARM)]*3
        check(f"base{t}", 3+t, edges, kids, list(range(1, 3+t)), 2+2*t, t)
        check(f"inside{t}", 3+t, edges, kids[:-1]+[(2, HOLE)], [], 2+2*t, t)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    main()
