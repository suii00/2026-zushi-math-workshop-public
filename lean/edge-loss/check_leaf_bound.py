"""Check the DFS leaf bound by constructing and repairing full plays."""
from collections import Counter
from functools import cache
from itertools import combinations

from check_feedback import graph, repair, subsets
from check_slope import independent, metrics


@cache
def alpha(adj):
    return max(len(s) for s in subsets(range(len(adj))) if independent(adj, s))


def extend(old, pegs, a, r):
    n = len(old)
    adj = [set(row) for row in old]+[set() for _ in range(r)]
    path = [a, *range(n, n+r)]
    for u, v in zip(path, path[1:]):
        adj[u].add(v)
        adj[v].add(u)
    state = set(pegs) | set(path[1:])
    moves = 0

    def jump(u, v, w):
        nonlocal moves
        assert u in adj[v] and w in adj[v]
        assert u != v and {u, v} <= state and w not in state
        state.symmetric_difference_update({u, v, w})
        moves += 1

    start = int(a in state)
    exceptional = False
    if start:
        # Prefer at most one collision, then a non-leaf for the detour.
        def choice(z):
            near = (old[z] & pegs)-{a}
            detour = [t for t in near if len(old[t]) > 1]
            kind = 0 if len(near) < 2 else (1 if detour else 2)
            return kind, z, min(detour or near, default=-1)
        kind, z, t = min(map(choice, old[a]))
        jump(n, a, z)
        if t >= 0:
            if kind == 1 and r >= 3:
                w = min(old[t]-{z})
                jump(z, t, w)
                if state & old[w]:
                    jump(min(state & old[w]), w, t)
            else:
                jump(t, z, a)
                exceptional = kind == 2

    for i in range(start+2, r+1, 2):
        jump(path[i], path[i-1], path[i-2])
    if not start and r >= 2 and old[a] & state:
        jump(min(old[a] & state), a, n)
        if r >= 4:
            jump(n, n+1, n+2)
        if r >= 6:
            jump(n+3, n+2, n+1)
    if start and r >= 3 and a in state:
        if exceptional:
            jump(a, n, n+1)
            if r >= 5:
                jump(n+2, n+1, n)
        else:
            jump(n, a, z)

    assert independent(adj, state)
    # Count independent sets on the old part, then optimize on the arm.
    new = max(len(s)+(r+1-int(a in s))//2 for s in subsets(range(n))
              if independent(old, s))
    assert moves+new-alpha(old)-r <= (2 if r == 1 else 1 if r == 2 else 3)
    return tuple(map(frozenset, adj)), state, moves


def dfs(adj, root, stats):
    n = len(adj)
    order, children, ends = [], [[] for _ in adj], set()
    paths = [[root]]

    def visit(u, arm):
        order.append(u)
        for w in sorted(adj[u]):
            if w in order:
                continue
            if children[u]:
                arm = [u]
                paths.append(arm)
            children[u].append(w)
            arm.append(w)
            visit(w, arm)
        if not children[u]:
            ends.add(u)
    visit(root, paths[0])
    assert len(order) == n
    assert [u for arm in paths for u in arm[1:]] == order[1:]
    beta = sum(map(len, adj))//2-n+1
    leaves = {i for i in range(n) if len(adj[i]) == 1}
    assert independent(adj, ends)
    assert len(paths) == len(ends) <= len(leaves-{root})+beta
    first = len(paths[0])
    previous = [frozenset({i-1, i+1} & set(range(first))) for i in range(first)]
    tree = tuple(previous)
    # The first path starts with U at sites 0,1.
    state = set(range(2, first))
    moves = 1
    for i in range(3, first, 2):
        assert {i, i-1} <= state and i-2 not in state
        state.symmetric_difference_update({i, i-1, i-2})
        moves += 1
    assert independent(tree, state) and moves+alpha(tree) == first
    for arm in paths[1:]:
        tree, state, extra = extend(tree, state, order.index(arm[0]), len(arm)-1)
        moves += extra
    assert moves+alpha(tree)-n <= 3*(len(ends)-1)
    original = tuple(frozenset(order[j] for j in tree[order.index(i)]) for i in range(n))
    assert all(original[i] <= adj[i] for i in range(n))
    cover = {i for i in range(n) for j in adj[i]-original[i] if i < j}
    extra = repair(original, adj, {order[i] for i in state}, cover)
    assert moves+extra+alpha(adj)-n <= 3*(len(leaves-{root})-1)+5*beta
    stats['roots'] += 1
    stats['branches'] += len(ends)-1
    stats['repairs'] += extra


def main():
    stats = Counter()
    for n in range(2, 7):
        vertices = set(range(n))
        for edges in subsets(list(combinations(vertices, 2))):
            adj = graph(n, edges)
            if len(metrics(adj, vertices, 0)) != n:
                continue
            stats['graphs'] += 1
            for x in range(n):
                dfs(adj, x, stats)
            if n <= 5:
                for s in subsets(vertices):
                    if independent(adj, s):
                        for a in vertices:
                            for r in range(1, 14):
                                extend(adj, s, a, r)
                                stats['arms'] += 1
    print(dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    main()
