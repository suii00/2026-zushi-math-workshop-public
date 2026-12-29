"""Direct checks of Saturated.md on connected graphs."""
from functools import cache
from itertools import chain, combinations

from check_surplus import graphs, vertices


def subsets(x):
    return map(frozenset, chain.from_iterable(combinations(x, i)
                                            for i in range(len(x) + 1)))


def components(neighbors):
    rest = set(neighbors)
    while rest:
        cc = {rest.pop()}
        while True:
            more = set().union(*(neighbors[v] for v in cc)) - cc
            if not more:
                break
            cc.update(more)
        rest -= cc
        yield cc


def validate(adj):
    nbs = {i: set(vertices(row)) for i, row in enumerate(adj)}
    if len(list(components(nbs))) != 1:
        return
    occupied = list(subsets(nbs))[:-1]

    @cache
    def children(p):
        return [p - {a, b} | {c} for b in p
                for a in p & nbs[b] for c in nbs[b] - p]

    @cache
    def terminal(p):
        return max(map(terminal, children(p)), default=len(p))

    @cache
    def within_two(p):
        out = set(children(p))
        out |= {r for q in out for r in children(q)}
        return out

    @cache
    def assigned(pegs, holes):
        if not pegs:
            return 0
        x = min(pegs)
        spare = pegs - {x}
        return max([assigned(spare, holes)] +
                   [1 + assigned(spare, holes - {y}) for y in holes & nbs[x]])

    @cache
    def pair_full(parts):
        if len(parts) < 2:
            return 0
        head, tail = parts[0], parts[1:]
        return max([pair_full(tail)] +
                   [1 + pair_full(tail[:j] + tail[j+1:]) for j, cc in enumerate(tail)
                    if any(nbs[u] & cc for u in head)])

    count = partial = necessary = paired = 0
    for target in subsets(nbs):
        if any(nbs[i] & target for i in target):
            continue
        maximal = all(nbs[i] & target for i in nbs.keys() - target)
        outer = frozenset(nbs.keys() - target)
        bipartite = {v: nbs[v] & (outer if v in target else target) for v in nbs}
        parts = [frozenset(cc) for cc in components(bipartite) if len(cc) > 1]
        score = {}
        for p in occupied:
            full = tuple(cc for cc in parts if cc <= p)
            paired += bool(pair_full(full))
            penalty = len(p & outer) - assigned(p & outer, target - p)
            score[p] = len(p & target) - penalty - len(full)
            assert score[p] + (2 if maximal else 1) * pair_full(full) <= terminal(p)
            count += 1
            partial += penalty > len(full)
            necessary += score[p] + len(full) > terminal(p)
        if maximal:
            for p in occupied:
                if children(p):
                    assert any(score[q] >= score[p] for q in within_two(p))
    return count, partial, necessary, paired


if __name__ == "__main__":
    data = [res for n in range(1, 7) for adj in graphs(n) if (res := validate(adj))]
    print(len(data), *(sum(column) for column in zip(*data)))
    # 0 and 1 are the centers, 2 and 3 adjacent to 0, 4 and 5 adjacent to 1.
    print(validate([14, 49, 1, 1, 2, 2]))
