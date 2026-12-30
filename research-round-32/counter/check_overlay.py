"""三辺の道の両端に置いた元点間に辺を加えたとき、指定根手数と補修を直接検算する。"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

from check_subdivide_small import independence, make_graph, minimum


def subsets(seq):
    for size in range(len(seq) + 1):
        yield from combinations(seq, size)


def boards():
    yield 1, (), (), ()
    for k in range(2, 5):
        options = list(combinations(range(k), 2))
        for length in range(k - 1, 5):
            for base in combinations_with_replacement(options, length):
                if not any(spanning(k, base)):
                    continue
                for size in range(5 - length):
                    if k + 2 * length + 4 * size > 12:
                        continue
                    for five in combinations_with_replacement(options, size):
                        yield from augment(k, base, five, options)


def augment(k, base, five, options):
    def rename(es, perm):
        return tuple(sorted(tuple(sorted((perm[i], perm[j]))) for i, j in es))

    copies = [(rename(base, p), rename(five, p), p) for p in permutations(range(k))]
    if min((b, f) for b, f, _ in copies) != (base, five):
        return
    group = [p for b, f, p in copies if (b, f) == (base, five)]
    for extra in subsets(options):
        if extra == min(rename(extra, p) for p in group):
            yield k, base, five, extra


def direct(k, base, five, extra):
    paths = [(i, j, d) for es, d in ((base, 3), (five, 5), (extra, 1)) for i, j in es]
    adj = make_graph(k, paths)
    core = make_graph(k, [(i, j, 1) for i, j in base + five + extra])
    alpha = independence(adj)
    assert alpha == len(base) + 2 * len(five) + independence(core)
    gaps = [len(adj) - 5 * (minimum(adj, x) + alpha - len(adj)) for x in range(len(adj))]
    assert min(gaps) > 0, (k, base, five, extra)
    return len(gaps), min(gaps)


def spanning(k, base):
    for tree in combinations(range(len(base)), k - 1):
        seen = {0}
        for _ in range(k - 1):
            for j in tree:
                if seen.intersection(base[j]):
                    seen.update(base[j])
        if len(seen) == k:
            yield set(tree)


def local_states(k, paths, tree):
    for core in subsets(list(range(k))):
        options = []
        for j, (v, w, p, u) in enumerate(paths):
            possible = [()]
            if v not in core:
                possible.append((w,))
            if j not in tree or u not in core:
                possible.append((p,))
            options.append(possible)
        for choice in product(*options):
            yield set(core).union(*choice)


def repair(k, paths, tree, marks, extra, state):
    cost = sum(1 if i in marks else 5 for i in state if i < k)
    arms = [[] for _ in range(k)]
    owned = [[] for _ in range(k)]
    short = set()
    old = set()
    for j, (v, w, p, u) in enumerate(paths):
        arms[v].append((w, p))
        arms[u].append((p, w))
        owned[v].append((w, p))
        old.update(((v, w), (w, p), (p, u)))
        if j not in tree:
            short.add(v)
            if p in state:
                cost += 4
    for v in range(k):
        if v in state and v not in marks and v not in short:
            if all(p in state for _, p in owned[v]):
                cost += 4
    links = old | set(extra)
    both = links | {(j, i) for i, j in links}
    used = 0

    def jump(i, j, h):
        nonlocal used
        assert (i, j) in both and (j, h) in both
        assert i in state and j in state and h not in state
        state.difference_update((i, j))
        state.add(h)
        used += 5

    def contacts(v):
        return sorted(i for e in extra if v in e and set(e) <= state for i in e if i != v)

    def independent():
        assert not any(i in state and j in state for i, j in old)

    def group(v):
        left = contacts(v)
        w, p = arms[v][0]
        jump(left[0], v, w)
        if p in state:
            jump(p, w, v)
            if len(left) >= 2:
                jump(left[1], v, w)
        independent()

    for j, (v, w, p, u) in enumerate(paths):
        if j not in tree and p in state and u in state:
            jump(u, p, w)
            if v in state:
                jump(v, w, p)
    independent()
    for v in range(k):
        choice = [u for u in contacts(v) if u in marks]
        empty = [w for w, p in owned[v] if p not in state]
        if choice and empty:
            jump(choice[0], v, empty[0])
            independent()
    for u in sorted(marks):
        if contacts(u):
            group(u)
    while any(contacts(v) for v in range(k)):
        group(max(range(k), key=lambda v: len(contacts(v))))
    assert used <= cost
    assert not any(i in state and j in state for i, j in links)


def local(k, base, extra):
    count = 0
    for tree in spanning(k, base):
        for selected in subsets(list(range(k))):
            marks = set(selected)
            if any(set(e) <= marks for e in base + extra):
                continue
            options = []
            for j, (a, b) in enumerate(base):
                w, p = k + 2 * j, k + 2 * j + 1
                options.append([(u, w, p, v) for u, v in ((a, b), (b, a)) if u not in marks])
            for paths in product(*options):
                for state in local_states(k, paths, tree):
                    repair(k, paths, tree, marks, extra, state)
                    count += 1
    return count


if __name__ == '__main__':
    cases = Counter()
    roots = Counter()
    checks = Counter()
    minimum_gap = {}
    for k, base, five, extra in boards():
        cases[k] += 1
        r, gap = direct(k, base, five, extra)
        roots[k] += r
        minimum_gap[k] = min(gap, minimum_gap.get(k, gap))
        if not five and 2 <= k <= 3 and len(base) <= 3:
            checks[k] += local(k, base, extra)
    for k in sorted(cases):
        print("order", k, cases[k], roots[k], minimum_gap[k])
    print("total", sum(cases.values()), sum(roots.values()), min(minimum_gap.values()))
    print("repairs", checks[2], checks[3])
