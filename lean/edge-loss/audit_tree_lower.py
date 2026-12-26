"""Second verifier for the lower bound in TreeOptimal.md (Python 3.12).

Distinguish all vertices, including leaves and children with equal records.
Build the boundary actions by projecting ordinary length-two jumps on a tree.
Use integer distance buckets, including the entire zero-cost closure.
"""
from collections import deque
from functools import cache
from itertools import combinations


ARM, STEM, GAME = range(3)
EMPTY = ("", 0, False, False)
PREFIX = ({"", "D", "DC", "U", "UC", "DL"}, {"", "D", "U", "DU", "UD"})
ARM_ZERO = {"D0", "D1", "DC1", "DL0", "DL1", "U0", "U1", "UC1"}
CHANGE = {(1, 0): "C", (-1, 0): "D", (-1, -1): "U", (-1, 1): "L", (0, 0): ""}
E_PRICE = {"": 0, "C": 2, "D": -1, "U": -1, "L": 0}
Y_PRICE = {"": 0, "C": 2, "D": 0, "U": -2, "L": 2}


def project(n, edges, joint, kids):
    # A jump crossing a child boundary cannot see beyond a root and one neighbour.
    boundary = [(n+2*i, n+2*i+1) for i in range(kids)]
    tree = edges + boundary + [(joint, r) for r, _ in boundary]
    adj = [set() for _ in range(n + 2*kids)]
    for a, b in tree:
        adj[a].add(b)
        adj[b].add(a)
    inside = set(range(n))
    result = []

    def arc(remove, place, outer=""):
        changes = []
        for i, pair in enumerate(boundary):
            delta = tuple(int(v in place) - int(v in remove) for v in pair)
            if action := CHANGE[delta]:
                changes.append((i, action))
        local_inc = len(place & inside) - len(remove & inside)
        cost = -local_inc - sum(E_PRICE[action] for _, action in changes)
        prices = cost + E_PRICE[outer], cost + Y_PRICE[outer]
        assert min(prices) >= 0
        result.append((sum(1 << v for v in remove & inside),
                       sum(1 << v for v in place & inside),
                       tuple(changes), outer, prices))

    arc(set(), {0}, "C")
    arc({0}, set(), "D")
    for i in adj[0]:
        assert i < n
        arc({0, i}, set(), "U")
        arc({0}, {i}, "L")
    for y, neighbours in enumerate(adj):
        for x, z in combinations(neighbours, 2):
            arc({x, y}, {z})
            arc({z, y}, {x})
    return result


@cache
def advance(record, letter, kind):
    word, parity, has_u, has_l = record
    if not word and letter not in ("D", "U"):
        return None
    if kind == GAME:
        return ("*", 0, False, False)
    word += letter
    if word not in PREFIX[kind]:
        word = "*"
    return (word, parity ^ int(letter in ("D", "U")),
            kind == STEM and (has_u or letter == "U"),
            kind == STEM and (has_l or letter == "L"))


@cache
def required(record, kind, peg):
    if kind == GAME:
        return 1
    word, parity, has_u, has_l = record
    key = word + str(peg)
    for value in range(4):
        if (value + parity) % 2 != 1:
            continue
        if kind == ARM and value == 0 and key not in ARM_ZERO:
            continue
        if kind == STEM and value == 0 and key != "D1" and not (has_l and not has_u):
            continue
        if kind == STEM and value == 1 and has_u and key not in ("DU0", "UD0"):
            continue
        return value
    raise AssertionError(record)


def check(label, kind, n, edges, joint, kids, child_kind, base):
    # For larger costs, base - n - pegs + cost >= 3, the largest possible demand.
    limit = 2*n - base + 2
    arcs = project(n, edges, joint, kids)
    independent = [not any(mask >> a & mask >> b & 1 for a, b in edges)
                   for mask in range(1 << n)]
    local = [[(mask ^ take ^ put, changes, op, price[kind == GAME])
              for take, put, changes, op, price in arcs
              if mask & take == take and not mask & put] for mask in range(1 << n)]

    layers = [deque() for _ in range(limit+1)]
    layers[0].append(((1 << n)-1, EMPTY, (EMPTY,)*kids))
    visited = set()
    audits = 0
    mingap = None
    for spent, todo in enumerate(layers):
        while todo:
            state = todo.popleft()
            if state in visited:
                continue
            visited.add(state)
            mask, outer, children = state
            if independent[mask] and outer != EMPTY and EMPTY not in children:
                bound = required(outer, kind, mask & 1)
                lower = base - n - mask.bit_count() + spent
                for child in children:
                    allowed = (0,) if mask >> joint & 1 else (0, 1)
                    lower += min(required(child, child_kind, p) for p in allowed)
                assert lower >= bound, (label, state, lower, bound)
                gap = lower - bound
                mingap = gap if mingap is None else min(mingap, gap)
                audits += 1

            for post, updates, letter, cost in local[mask]:
                if spent + cost > limit:
                    continue
                out = advance(outer, letter, kind) if letter else outer
                if out is None:
                    continue
                new = list(children)
                for i, action in updates:
                    new[i] = advance(new[i], action, child_kind)
                    if new[i] is None:
                        break
                else:
                    successor = post, out, tuple(new)
                    if successor not in visited:
                        layers[spent+cost].append(successor)
    assert audits > 0
    print(label, ("arm", "stem", "game")[kind], limit, len(visited), audits, mingap)
    return len(visited), audits


def verify():
    yield check("short", ARM, 3, [(0, 1), (1, 2)], 0, 0, None, 3)
    long = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (5, 6), (6, 7)]
    yield check("long", ARM, 8, long, 0, 0, None, 7)
    for kind in (STEM, GAME):
        join = [(0, 1), (1, 2), (2, 3), (1, 4)]
        yield check("join", kind, 5, join, 3, 2, STEM, 3)
        for t in range(6):
            six = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5)] + [(1, 6+i) for i in range(t)]
            yield check(f"six+{t}", kind, 6+t, six, 1, 0, None, 7+2*t)
            triple = [(0, 1)] + [(1, 2+i) for i in range(t)]
            yield check(f"triple+{t}", kind, 2+t, triple, 1, 3, ARM, 2+2*t)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    counts = list(verify())
    print("checks", len(counts), "states", sum(s for s, _ in counts),
          "terminal", sum(t for _, t in counts))
