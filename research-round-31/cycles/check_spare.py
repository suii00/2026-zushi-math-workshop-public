"""Capacity.md §2. Compare support and all orders with an exhaustive finite search."""

from functools import cache
from itertools import combinations_with_replacement, permutations, product


def subsets(xs):
    xs = list(xs)
    for mask in range(1 << len(xs)):
        yield frozenset(v for j, v in enumerate(xs) if mask >> j & 1)


def moves(vertices):
    for v in (-1, *vertices):
        for out in subsets(set(vertices) - {v}):
            if v != -1 or out:
                yield v, out


def reaches(x, actions):
    seen = {-1} | {i for i, count in enumerate(x) if count}
    size = 0
    while len(seen) != size:
        size = len(seen)
        for i, out in actions:
            if i in seen:
                seen.update(out)
    return all(i in seen for i, _ in actions)


def feedback_sets(tight, actions):
    for extra in sorted(subsets(tight), key=len):
        live = tight - extra
        while live:
            used = set().union(*(out for i, out in actions if i in live))
            if live <= used:
                break
            live &= used
        if not live:
            yield extra


def legal(x, actions, source_order, capacity, extra):
    @cache
    def run(stock, mask):
        if not mask:
            return True
        next_source = next((i for i in source_order if mask >> i & 1), -1)
        for j, (v, out) in enumerate(actions):
            if not (mask >> j & 1):
                continue
            y = list(stock)
            if v == -1:
                if j != next_source:
                    continue
            elif y[v]:
                y[v] -= 1
            else:
                continue
            for i in out:
                y[i] += 1
            excess = [i for i in out if y[i] > capacity[i]]
            if any(i not in extra for i in excess):
                continue
            if sum(max(0, a - b) for a, b in zip(y, capacity)) > 1:
                continue
            if run(tuple(y), mask ^ (1 << j)):
                return True
        return False

    return run(x, (1 << len(actions)) - 1)


def check(b, bound):
    vertices = range(len(b))
    opts = list(moves(vertices))
    count = works = total = need = 0
    for k in range(1, bound + 1):
        for acts in combinations_with_replacement(opts, k):
            net = [sum((i in out) - (i == v) for v, out in acts) for i in vertices]
            sources = [i for i, (v, _) in enumerate(acts) if v == -1]
            domains = [range(max(0, -d), min(c, c - d) + 1) for c, d in zip(b, net)]
            for x in product(*domains):
                count += 1
                if not reaches(x, acts):
                    assert not legal(x, acts, sources, b, set(vertices))
                    continue
                works += 1
                tight = {i for i in vertices if x[i] + net[i] == b[i]}
                valid = []
                for extra in feedback_sets(tight, acts):
                    if not any(prev <= extra for prev in valid):
                        valid.append(extra)
                assert valid
                for order in permutations(sources):
                    if valid[0] and not legal(x, acts, order, b, set()):
                        need += 1
                    for extra in valid:
                        total += 1
                        assert legal(x, acts, order, b, extra), (x, acts, order, extra)
    print(b, bound, count, works, total, need)


if __name__ == "__main__":
    check((1, 1, 1), 4)
    check((1, 2, 2), 4)
    check((1, 1, 1, 1), 3)
