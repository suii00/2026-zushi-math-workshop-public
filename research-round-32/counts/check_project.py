"""根のある盤で全ての合法な順を試し、射影と独立代表で得る終点を照合する。"""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        adj = [set() for _ in range(n)]
        for j, (u, v) in enumerate(edges):
            if mask >> j & 1:
                adj[u].add(v)
                adj[v].add(u)
        seen = {0}
        for _ in range(n - 1):
            seen |= set().union(*(adj[i] for i in seen))
        if len(seen) == n:
            yield adj


def direct(adj, paths, limit):
    """駒を追う。C,D,L のみの到達集合を各段で閉じる。"""
    full = (1 << len(adj)) - 1

    def closure(states):
        todo = list(states)
        while todo:
            state = todo.pop()
            following = [state ^ 1]
            if state & 1:
                following.extend(state - 1 + (1 << v) for v in adj[0]
                                 if not state >> v & 1)
            for other in following:
                if other not in states:
                    states.add(other)
                    todo.append(other)

    level = {(): {full}}
    for q in range(limit + 1):
        next_level = defaultdict(set)
        for key, states in level.items():
            closure(states)
            if q == limit:
                continue
            for state in states:
                for i, (a, b, c) in enumerate(paths):
                    if state >> a & 1 and state >> b & 1 and not state >> c & 1:
                        y = state ^ (1 << a) ^ (1 << b) ^ (1 << c)
                        next_level[tuple(sorted(key + (i,)))].add(y)
        yield level
        level = next_level


def projected(adj):
    """穴を追う。H の辺と P から有料手を作り、元の三点に対応させる。"""
    moves = {}
    boundary = adj[0]
    for u in range(1, len(adj)):
        for v in adj[u] - {0}:
            for w in adj[v] - {0, u}:
                moves[w, v, u] = 1 << u, (1 << v) + (1 << w)
            if u in boundary:
                moves[v, u, 0] = 0, (1 << u) + (1 << v)
                moves[0, u, v] = 1 << v, 1 << u
    for u, w in permutations(boundary, 2):
        moves[w, 0, u] = 1 << u, 1 << w
    return moves


def predicted(adj, moves):
    """各部分集合を直接評価し、独立性以外の条件を満たす全 R を返す。"""
    bits = [1 << i for i in range(1, len(adj))]
    boundary = {1 << i for i in adj[0]}
    z, optional = 0, []
    for v in bits:
        y = sum(bool(dest & v) - (p == v) for p, dest in moves)
        if y < 0 or (v not in boundary and y > 1):
            return None
        if y == 0:
            z |= v
        elif v in boundary:
            optional.append(v)
    active = sum({p for p, _ in moves})
    ones = []
    subset = active
    while subset:
        e = sum(not p & subset and bool(dest & subset) for p, dest in moves)
        if not e:
            return set()
        if e == 1:
            ones.append(subset)
        subset = (subset - 1) & active
    minimal = [s for s in ones if not any(t != s and t & s == t for t in ones)]
    assert all(not a & b for a, b in combinations(minimal, 2))
    candidates = (z + sum(v for j, v in enumerate(optional) if i >> j & 1)
                  for i in range(1 << len(optional)))
    return {r for r in candidates if all(r & s for s in minimal)}


def check(n, limit):
    inputs = multisets = balance = reachable = independent = 0
    for adj in graphs(n):
        inputs += 1
        paths = [(a, b, c) for a, b, c in permutations(range(n), 3)
                 if b in adj[a] and c in adj[b]]
        lookup = projected(adj)
        assert set(lookup) == set(paths)
        rules = [lookup[path] for path in paths]
        terminal = {r for r in range(0, 1 << n, 2)
                    if all(not (r >> i & r >> j & 1)
                           for i in range(n) for j in adj[i])}
        for q, level in enumerate(direct(adj, paths, limit)):
            for key in combinations_with_replacement(range(len(paths)), q):
                multisets += 1
                result = predicted(adj, [rules[i] for i in key])
                balance += int(result is not None)
                actual = {r for r in level.get(key, ()) if not r & 1}
                assert (result or set()) == actual, (adj, key, result, actual)
                reachable += bool(actual)
                independent += bool(actual & terminal)
    print(n, limit, inputs, multisets, balance, reachable, independent)


if __name__ == "__main__":
    for size, length in enumerate((0, 0, 7, 5, 3), start=1):
        check(size, length)
