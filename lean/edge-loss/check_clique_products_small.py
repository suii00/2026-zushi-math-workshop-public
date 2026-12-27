"""Independent terminal sets and bounded DFS extension proof in CliqueProducts.md."""

from collections import Counter
from functools import cache
from itertools import permutations
import sys

from check_rank_three_small import WORDS, PAIRS
from check_small_fans import roots, tree, tables, inside, masks
from check_theta_products_small import GROUPS, possible, works


TWO = (("D", "UC"), ("UCD", "DUC"))
EIGHT = GROUPS + (TWO[1],)
FEES = tuple(5*(w.count("C")+w.count("L")-w.count("U")) for w in WORDS)


def family(lines, patterns):
    count = int(next(lines))
    rows = [tuple(map(int, next(lines).split())) for _ in range(count)]
    assert rows and all(len(r) == 41 for r in rows)
    assert all(possible(words) for words in patterns)
    assert all(any(works(r[1:], w) for w in patterns) for r in rows if r[1] == -1000)

    @cache
    def mask(column, limit):
        return sum(1 << j for j, row in enumerate(rows) if row[column] <= limit)

    labels = (mask(0, 0), mask(0, 1)^mask(0, 0))

    def test(n, t, alpha, counts, strict):
        fields = [n+5*(v-alpha) if v >= 0 else -1000 for v in counts]
        if strict and not any(v > cost for v, cost in zip(fields[::2], FEES)):
            return False
        fields.extend(fields[i]+fields[j] if min(fields[i], fields[j]) > -1000 else -1000
                      for i, j in PAIRS)
        hit = labels[t]
        for j, v in enumerate(fields, 1):
            hit &= mask(j, v)
            if not hit:
                return False
        return True

    return test


def play(n, edges, ports):
    # Each bit position corresponds to a whole configuration. Compare
    # check_small_fans.terminals; here any boundary vertex can act.
    at, size, pair = tables(n)
    independent = (1 << (1 << n))-1
    graph = [[] for _ in range(n)]
    for i, j in edges:
        independent &= ~pair[i, j]
        graph[i].append(j)
        graph[j].append(i)
    jumps = [(at[i] & at[j] & ~at[k], (1 << k)-(1 << j)-(1 << i))
             for j, ns in enumerate(graph) for i, k in permutations(ns, 2)]

    def close(states):
        while True:
            old = states
            for test, delta in jumps:
                part = states & test
                states |= part << delta if delta > 0 else part >> -delta
            if old == states:
                return states

    empty = independent
    for x in ports:
        empty &= ~at[x]
    paths = {"": 1 << ((1 << n)-1)}
    terminals = []
    for w in WORDS:
        if w:
            prev, letter = paths[w[:-1]], w[-1]
            after = 0
            for x in ports:
                if letter == "C":
                    after |= (prev & ~at[x]) << (1 << x)
                elif letter == "D":
                    after |= (prev & at[x]) >> (1 << x)
                else:
                    for y in graph[x]:
                        if letter == "U":
                            after |= (prev & at[x] & at[y]) >> ((1 << x)+(1 << y))
                        else:
                            assert letter == "L"
                            part = prev & at[x] & ~at[y]
                            delta = (1 << y)-(1 << x)
                            after |= part << delta if delta > 0 else part >> -delta
            paths[w] = close(after)
        terminals.extend((paths[w] & independent, paths[w] & empty))

    def largest(bitset):
        return next((k for k in range(n, -1, -1) if size[k] & bitset), -1)

    return independent, empty, terminals, largest


def expressions(limit, whole, many):
    # Ordered binary expression trees. Keep repetitions to exercise
    # distinct assembly orders for the same graph.
    forms = {1: [((), (0,))]}
    counts = Counter()
    for n in range(2, limit+1):
        forms[n] = []
        for k in range(1, n):
            for left, x in forms[k]:
                for right, z in forms[n-k]:
                    y = tuple(i+k for i in z)
                    edges = (left + tuple((a+k, b+k) for a, b in right)
                             + tuple((a, b) for a in x for b in y))
                    for ports in (x, x+y):
                        forms[n].append((edges, ports))
                        independent, empty, terms, largest = play(n, edges, ports)
                        alpha = largest(independent)
                        t = alpha-largest(empty)
                        vals = tuple(map(largest, terms))
                        assert whole(n, t, alpha, vals, False)
                        if len(ports) > 1:
                            assert many(n, t, alpha, vals, True)
                        counts[len(ports) > 1] += 1
    print("single", counts[False], "multiple", counts[True], "fields", 40*counts.total())


def check(n, edges, optional, stats, whole):
    stats[0] += 1
    at, size, pair = tables(n)
    independent, empty, terms, largest = play(n, edges, (0,))
    safe = independent
    for h in optional:
        safe &= ~pair[h]
    degree = sum(0 in h for h in edges)
    may_branch = degree+sum(0 in h for h in optional) >= 2

    def test(vals, t, alpha):
        return whole(n, t, alpha, vals, not t or may_branch)

    def scores(allowed):
        return tuple(largest(v & allowed) for v in terms)

    upper = []
    guaranteed = scores(safe)
    for t in (0, 1):
        # A maximum set with membership t at the root exists. If t=1,
        # avoiding the root must reduce the optimum by one.
        marks = independent & at[0] if t else empty
        low = max(largest(safe), largest(safe & empty)+t)
        alpha = largest(marks)
        while alpha >= low and not test(guaranteed, t, alpha):
            for mark in masks(marks & size[alpha]):
                avoid = independent
                for h in optional:
                    if not inside(mark, h):
                        avoid &= ~pair[h]
                if not test(scores(avoid), t, alpha):
                    break
            else:
                alpha -= 1
                continue
            upper.append((t, alpha))
            break
    if not upper:
        return
    values = tuple(map(largest, terms))
    if not optional:
        alpha = largest(independent)
        assert test(values, alpha-largest(empty), alpha)
        return
    if not all(test(values, t, alpha) for t, alpha in upper):
        stats[1] += 1
        if degree < 2 and may_branch:
            h = min(h for h in optional if 0 in h)
            check(n, edges, optional-{h}, stats, whole)
            check(n, edges | {h}, optional-{h}, stats, whole)
            return
        # With no added edge the exact bit and independence number apply.
        alpha = largest(independent)
        assert test(values, alpha-largest(empty), alpha)
        choices = optional
    else:
        # Keeping a maximum-size terminal in each column suffices for
        # every (t, alpha) not yet discharged. Prefer reusing a terminal.
        choices, used = set(), set()
        for states, best in sorted(zip(terms, values), key=lambda p: -p[1]):
            if best < 0 or states & safe & size[best]:
                continue
            if any(states & size[best] & (1 << s) for s in used):
                continue
            witness = min(masks(states & size[best]),
                          key=lambda s: sum(inside(s, h) for h in optional-choices))
            used.add(witness)
            choices.update(h for h in optional if inside(witness, h))
        assert choices
        stats[2] += 1
    for h in sorted(choices):
        optional = optional-{h}
        check(n, edges | {h}, optional, stats, whole)


def run(lines):
    whole, many = family(lines, EIGHT), family(lines, TWO)
    assert not any(line.strip() for line in lines)
    expressions(7, whole, many)
    for n in range(2, 13):
        stats = [0, 0, 0]
        for shape in roots(n):
            check(*tree(shape), stats, whole)
        print(n, len(roots(n)), *stats, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    run(iter(sys.stdin))
