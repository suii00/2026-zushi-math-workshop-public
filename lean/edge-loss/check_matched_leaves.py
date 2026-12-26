"""Direct play on small matched trees with extra leaves, without word tables."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations

from check_weighted_small import generate, key


def test(graph, target, holes, need, hub=None):
    n = len(graph)
    full = (1 << n)-1
    moves = [(1 << i | 1 << j, 1 << k) for j in range(n) for i, k in permutations(graph[j], 2)]
    adj = [sum(1 << j for j in row) for row in graph]

    @cache
    def match(c, a):
        if not c or not a:
            return 0
        v = c & -c
        best = match(c-v, a)
        avail = a & adj[v.bit_length()-1]
        while avail:
            w = avail & -avail
            best = max(best, 1+match(c-v, a-w))
            avail -= w
        return best

    reached = {full ^ (1 << i) for i in holes}
    todo = list(reached)
    for p in todo:
        if hub is None or not (p >> hub & 1):
            c = p & ~target
            score = (p & target).bit_count()-2*(c.bit_count()-match(c, target & ~p))
            if 9*score >= need:
                match.cache_clear()
                return True
        for take, put in moves:
            if p & take == take and not p & put:
                q = p ^ take ^ put
                if q not in reached:
                    reached.add(q)
                    todo.append(q)
    match.cache_clear()
    return False


def fan(tree, target, root, count, need):
    n = len(tree)
    hub = n*count
    graph = [set() for _ in range(hub+1)]
    union = 0
    for offset in range(0, hub, n):
        for i, row in enumerate(tree):
            graph[i+offset].update(j+offset for j in row)
        graph[root+offset].add(hub)
        graph[hub].add(root+offset)
        union |= target << offset
    return test(graph, union, [hub], count*need, hub)


def trees():
    for k in range(1, 5):
        seen = set()
        for tree in generate(k):
            shape = key(tree)
            if shape in seen:
                continue
            seen.add(shape)
            for target in range(1 << (2*k)):
                selected = {i for i in range(2*k) if target >> i & 1}
                if any(selected & tree[i] for i in selected):
                    continue
                for a in range(min(len(selected), 10-2*k)+1):
                    for at in combinations(sorted(selected), a):
                        graph = [row.copy() for row in tree]
                        for i in at:
                            graph[i].add(len(graph))
                            graph.append({i})
                        yield graph, target, at, 4*k-24*(k-len(selected))-15*a


def main():
    stat = Counter()
    for tree, target, at, need in trees():
        stat["trees and targets"] += 1
        for i, x in enumerate(at):
            leaf = len(tree)-len(at)+i
            assert test(tree, target, [x, leaf], need+2), (tree, target, x)
            stat["leaf starts"] += 1
        if len(tree) <= 6:
            for x in range(len(tree)):
                for k in range(1, 4):
                    if fan(tree, target, x, k, need):
                        stat[f"first {k}"] += 1
                        break
                else:
                    raise AssertionError((tree, target, x))
    print(dict(stat))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
