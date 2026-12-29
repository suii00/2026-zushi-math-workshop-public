"""Problem 13. Decompose one-input counts and construct an uncapacitated SLP.

Moves are (input_vertex, output_tuple) with one input, no output at that
vertex. Counts, demands and capacities are nonnegative Python integers.
This file implements the constructive part of Forest.md without LP packages.
"""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm


def validate(moves, count, x, t):
    n = len(x)
    if (len(t) != n or len(moves) != len(count)
            or any(type(v) is not int or v < 0 for v in (*x, *t, *count))):
        raise ValueError("Malformed counts or markings")
    state = list(x)
    for (p, out), c in zip(moves, count):
        if (not 0 <= p < n or len(out) != n or out[p] != 0
                or any(type(v) is not int or v < 0 for v in out)):
            raise ValueError("Malformed one-input move")
        state[p] -= c
        for v, k in enumerate(out):
            state[v] += k*c
    if state != list(t):
        raise ValueError("Unbalanced instance")


def dependence(columns, support):
    """An integer relation on one dependent column and earlier independent ones."""
    pivots = {}
    for j in support:
        row = list(map(Fraction, columns[j]))
        coefficients = {j: Fraction(1)}
        for p, (vector, rel) in pivots.items():
            if not row[p]:
                continue
            multiplier = row[p]
            row = [a - multiplier*b for a, b in zip(row, vector)]
            for i, v in rel.items():
                coefficients[i] = coefficients.get(i, 0) - multiplier*v
        p = next((i for i, v in enumerate(row) if v), None)
        if p is not None:
            d = row[p]
            pivots[p] = ([v/d for v in row], {i: v/d for i, v in coefficients.items()})
            continue
        den = lcm(*(v.denominator for v in coefficients.values()))
        ints = {i: int(den*v) for i, v in coefficients.items() if v}
        factor = gcd(*ints.values())
        return {i: v//factor for i, v in ints.items()}
    raise AssertionError("Expected a nonzero kernel")


def subtract(values, ray):
    amount = min(values[i]/v for i, v in ray.items() if v > 0)
    for i, v in ray.items():
        values[i] -= amount*v
        assert values[i] >= 0
        if not values[i]:
            del values[i]
    return amount


def rays(columns, counts):
    current = {j: Fraction(c) for j, c in enumerate(counts) if c}
    while current:
        work = current.copy()
        while True:
            r = dependence(columns, work)
            # A positive relation can occur on a smaller support too.
            if all(v > 0 for v in r.values()):
                break
            subtract(work, r)
        yield r, subtract(current, r)


def distinct_spine(moves, choices):
    """Find a simple oriented cycle. Start at the only branching point if any."""
    branching = [v for v in choices if len(choices[v]) == 2]
    assert len(branching) <= 1
    start = branching[0] if branching else next(iter(choices))
    if not branching:
        seen, edges = {}, []
        p = start
        # A source cycle is found by following incoming edges backwards.
        while p not in seen:
            seen[p] = len(edges)
            i = next(i for ids in choices.values() for i in ids if moves[i][1][p])
            edges.append((i, p))
            p = moves[i][0]
        return tuple(reversed(edges[seen[p]:]))
    previous = {}
    queue = deque([start])
    while queue:
        p = queue.popleft()
        for i in choices[p]:
            for v, q in enumerate(moves[i][1]):
                if not q or v in previous:
                    continue
                previous[v] = i
                if v == start:
                    loop = [(i, start)]
                    while p != start:
                        loop.append((previous[p], p))
                        p = moves[previous[p]][0]
                    return tuple(reversed(loop))
                queue.append(v)
    raise AssertionError("Missing cycle through the branching point")


@dataclass
class Trees:
    # choice[v] is the move used at v, -1 an exit, -2 an unused point.
    choice: tuple
    roots: list


@dataclass
class Ring:
    choice: tuple
    # (move index, next vertex) on each directed edge.
    spine: tuple
    copies: int


def downstream(moves, choice):
    """Children before parents on a deterministic policy."""
    todo = {v for v, a in enumerate(choice) if a >= 0}
    order = []
    while todo:
        ready = [v for v in sorted(todo) if not any(moves[choice[v]][1][w] for w in todo)]
        if not ready:
            raise ValueError("Cyclic policy")
        for v in ready:
            assert all(not z or choice[w] != -2 for w, z in enumerate(moves[choice[v]][1]))
        order.extend(ready)
        todo.difference_update(ready)
    return order


def expose(moves, bags, bare, required):
    """Expose a path down to one requested real action, retaining all side trees."""
    p = moves[required][0]
    for bag in bags:
        if bag.choice[p] != required:
            continue
        parent = {v: None for v, c in enumerate(bag.roots) if c}
        queue = deque(parent)
        while queue and p not in parent:
            u = queue.popleft()
            a = bag.choice[u]
            if a >= 0:
                for v, q in enumerate(moves[a][1]):
                    if q and v not in parent:
                        parent[v] = u
                        queue.append(v)
        if p not in parent:
            continue
        v = p
        while v is not None:
            a = bag.choice[v]
            bare.append(a)
            bag.roots[v] -= 1
            for w, q in enumerate(moves[a][1]):
                bag.roots[w] += q
            v = parent[v]
        assert min(bag.roots) >= 0
        return
    raise AssertionError("Requested action missing from all open trees")


def decompose(moves, count, initial, terminal, keep=2):
    """Supply initial and consume terminal as marks. Return bare actions, trees, rings."""
    validate(moves, count, initial, terminal)
    n, m = len(initial), len(moves)
    choices = tuple(moves) + tuple(
        (-1, tuple(int(u == v) for u in range(n))) for v in range(n)
    ) + tuple((v, (0,)*n) for v in range(n))
    all_count = (*count, *initial, *terminal)
    columns = [tuple(k - int(p == v) for v, k in enumerate(out)) for p, out in choices]
    bare, trees, closed = [], [], []
    residual = list(all_count)

    def policy(indices):
        rule = [-2]*n
        for i in indices:
            p = choices[i][0]
            assert p >= 0 and rule[p] == -2
            rule[p] = i if i < m else -1
        return tuple(rule)

    def bag(rule, roots):
        if any(roots):
            downstream(moves, rule)
            trees.append(Trees(rule, roots))

    for ray, amount in rays(columns, all_count):
        full = int(amount)
        tail = {i: int((amount-full)*c) for i, c in ray.items() if int((amount-full)*c)}
        by_source = {}
        for i, c in ray.items():
            residual[i] -= full*c + tail.get(i, 0)
            by_source.setdefault(choices[i][0], []).append(i)
        if -1 in by_source:
            start, = by_source.pop(-1)
            assert ray[start] == 1
            rule = policy(i for i in ray if i != start)
            roots = [0]*n
            roots[start-m] = full
            bag(rule, roots)
        elif full:
            spine = distinct_spine(choices, by_source)
            if any(len(xs) == 2 for xs in by_source.values()):
                omit = {spine[0][0]}
            else:
                omit = {i for i, v in spine}
            rule = policy(i for i in ray if i not in omit)
            downstream(moves, rule)
            # Open a bounded number of copies so any desired action can be exposed.
            direct = min(keep, full)
            roots = [0]*n
            for i, target in spine:
                assert i < m and choices[i][1][target]
                bare.extend([i]*direct)
                for v, q in enumerate(moves[i][1]):
                    roots[v] += direct*(q-int(v == target))
            bag(rule, roots)
            if full > direct:
                closed.append(Ring(rule, spine, full-direct))

        roots = [0]*n
        for i, c in tail.items():
            p, out = choices[i]
            assert p >= 0
            roots[p] += c
            for v, q in enumerate(out):
                roots[v] -= c*q
        while any(v < 0 for v in roots):
            v = next(j for j, x in enumerate(roots) if x < 0)
            assert roots[v] == -1
            i = next(j for j in tail if tail[j] and choices[j][1][v])
            assert i < m
            tail[i] -= 1
            bare.append(i)
            p, out = moves[i]
            roots[p] -= 1
            for w, q in enumerate(out):
                roots[w] += q
        bag(policy(i for i in tail if tail[i]), roots)

    assert all(0 <= c <= m+2*n for c in residual)
    for i, c in enumerate(residual[:m]):
        bare.extend([i]*c)
    bag((-1,)*n, residual[m+n:])
    for i, c in enumerate(count):
        while bare.count(i) < min(keep, c):
            expose(moves, trees, bare, i)
    return bare, trees, closed


def attach(moves, initial, bare, trees):
    """Attach individual slots without expanding equal root trees."""
    n = len(initial)
    have = [[] for _ in range(n)]
    owners = {}
    for source, out in [(-1, initial)] + [(i, moves[a][1]) for i, a in enumerate(bare)]:
        for v, q in enumerate(out):
            if q:
                have[v].append([source, q])
                owners[source, v] = []
    pred = [None]*len(bare)
    for i, a in enumerate(bare):
        p = moves[a][0]
        row = have[p][-1]
        pred[i] = (row[0], p)
        owners[pred[i]].append(i)
        row[1] -= 1
        if not row[1]:
            have[p].pop()
    for j, bag in enumerate(trees):
        for v, copies in enumerate(bag.roots):
            while copies:
                row = have[v][-1]
                batch = min(copies, row[1])
                owners[row[0], v].append((j, v, batch))
                copies -= batch
                row[1] -= batch
                if not row[1]:
                    have[v].pop()
    assert not any(have)

    def ancestors(i):
        seen = set()
        while i >= 0 and i not in seen:
            seen.add(i)
            i = pred[i][0]
        return i

    def swap(slot, i):
        previous = pred[i]
        assert previous[1] == slot[1]
        old = owners[slot].pop()
        if isinstance(old, int):
            pred[old] = previous
        else:
            j, v, c = old
            if c > 1:
                owners[slot].append((j, v, c-1))
            old = (j, v, 1)
        owners[previous].remove(i)
        owners[previous].append(old)
        owners[slot].append(i)
        pred[i] = slot

    via = {v: None for v, q in enumerate(initial) if q}
    queue = deque(via)
    while queue:
        v = queue.popleft()
        for i, a in enumerate(bare):
            p, out = moves[a]
            if p == v:
                for w, q in enumerate(out):
                    if q and w not in via:
                        via[w] = (v, i)
                        queue.append(w)
    if any(moves[a][0] not in via for a in bare):
        raise ValueError("An input cannot be reached from the initial marking")

    for _ in range(len(bare)+1):
        top = next((c for i in range(len(bare)) if (c := ancestors(i)) >= 0), None)
        if top is None:
            return owners
        goal = moves[bare[top]][0]
        path = []
        v = goal
        while via[v] is not None:
            w, i = via[v]
            path.append((i, v))
            v = w
        slot = (-1, v)
        for i, v in reversed(path):
            a = ancestors(i)
            if a >= 0:
                swap(slot, i)
                if a == i:
                    break
            slot = (i, v)
        else:
            swap(slot, top)
    raise AssertionError("Cycle count did not decrease")


class SLP:
    """Rules are empty, a singleton terminal index, or a pair of earlier rule numbers."""

    def __init__(self):
        self.rules = [()]

    def add(self, rule):
        self.rules.append(rule)
        return len(self.rules)-1

    def concat(self, nodes):
        answer = 0
        for node in nodes:
            if node:
                answer = self.add((answer, node)) if answer else node
        return answer

    def power(self, node, count):
        assert count >= 0
        factors = []
        while node and count:
            if count % 2:
                factors.append(node)
            count //= 2
            if count:
                node = self.add((node, node))
        return self.concat(factors)

    def consume(self, other, root, reverse=False, shift=0):
        mapping = []
        for rule in other.rules:
            if len(rule) == 2:
                a, b = (rule[::-1] if reverse else rule)
                mapping.append(self.add((mapping[a], mapping[b])))
            elif rule:
                mapping.append(self.add((shift+rule[0],)))
            else:
                mapping.append(0)
        return mapping[root]


def unbounded(moves, count, x, t):
    """Return (SLP, start_rule). No upper capacities."""
    bare, trees, closed = decompose(moves, count, x, t, keep=1)
    owners = attach(moves, x, bare, trees)
    grammar = SLP()
    symbols = [grammar.add((a,)) for a in range(len(moves))]

    def branch(a, values, skip=None):
        pieces = [symbols[a]]
        for v, k in enumerate(moves[a][1]):
            c = k - int(v == skip)
            if c:
                pieces.append(grammar.power(values[v], c))
        return grammar.concat(pieces)

    def roots(rule):
        values = [0]*len(rule)
        for v in downstream(moves, rule):
            values[v] = branch(rule[v], values)
        return values

    bags = [roots(bag.choice) for bag in trees]
    inserted = [[] for _ in bare]
    for ring in closed:
        values = roots(ring.choice)
        period = grammar.concat(branch(a, values, v) for a, v in ring.spine)
        anchor = bare.index(ring.spine[0][0])
        inserted[anchor].append(grammar.power(period, ring.copies))

    children = [[] for _ in range(len(bare)+1)]  # -1 is the initial marking
    for (source, _), kids in owners.items():
        children[source].extend(kids)
    order = [-1]
    for i in order:
        order.extend(c for c in children[i] if isinstance(c, int))
    assert len(order) == len(bare)+1
    result = [None]*len(order)
    for i in reversed(order):
        seq = [] if i < 0 else inserted[i]+[symbols[bare[i]]]
        for c in children[i]:
            if isinstance(c, int):
                seq.append(result[c])
            else:
                j, v, k = c
                seq.append(grammar.power(bags[j][v], k))
        result[i] = grammar.concat(seq)
    return grammar, result[-1]
