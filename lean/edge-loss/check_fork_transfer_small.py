"""Exact local replay costs on small forks. See ForkTransfer.md."""
from collections import deque
from itertools import combinations, permutations


def minimum(edges, root, mode, occupied):
    """Count C and the replay as zero. A vacant old root stays vacant."""
    vertices = frozenset(v for e in edges for v in e)
    neighbors = {v: {b for a, b in edges if a == v} |
                    {a for a, b in edges if b == v} for v in vertices}
    jumps = [(a, b, c) for b in vertices for a, c in permutations(neighbors[b], 2)]
    start = (vertices, False)
    todo = deque([start])
    dist = {start: 0}
    answer = 1000
    while todo:
        pegs, played = state = todo.popleft()

        def put(next_pegs, cost=1, done=played):
            target = (next_pegs, done)
            value = dist[state] + cost
            if value < dist.get(target, 1000):
                dist[target] = value
                if cost:
                    todo.append(target)
                else:
                    todo.appendleft(target)

        if played and all(not {a, b} <= pegs for a, b in edges):
            answer = min(answer, dist[state])
        # Local operations avoid the old root, except when replay is
        # over and that vertex ended occupied. In that case all ordinary
        # operations on the extended tree, including refills, are legal.
        allow = played and occupied
        for a, b, c in jumps:
            if (allow or 0 not in (a, b, c)) and {a, b} <= pegs and c not in pegs:
                put((pegs - {a, b}) | {c})
        if root in pegs:
            put(pegs - {root})
            for v in neighbors[root]:
                if allow or v:
                    put((pegs - {root}) ^ {v})
        else:
            put(pegs | {root}, 0)
        if played:
            continue
        old = {0} if occupied else set()
        if mode == "D" and 1 in pegs:
            rest = (pegs - {0, 1}) | old
            if root == 1:
                put(rest, 0, True)
            for v in neighbors[1] - pegs:
                put(rest | {v}, 0, True)
        if mode == "U" and 1 not in pegs:
            put((pegs - {0}) | old | {1}, 0, True)
    assert answer < 1000
    return answer


def run():
    count = 0
    for mode, end, target in (("D", 0, 2), ("D", 1, 4), ("U", 0, 5), ("U", 1, 11)):
        best = -1000
        example = None
        for n in range(3, 9):
            for t in range(1, n - 1):
                for p in range(1, (n - t) // 2 + 1):
                    q = n - t - p
                    edges = [(i, i + 1) for i in range(n) if i != t + p]
                    edges.append((t, t + p + 1))
                    alpha = max(k for k in range(n + 1)
                                for s in combinations(range(1, n + 1), k)
                                if all(i not in s or j not in s for i, j in edges))
                    assert alpha == max(t//2 + (p+1)//2 + (q+1)//2,
                                        (t+1)//2 + p//2 + q//2)
                    for root in range(1, n + 1):
                        cost = minimum(edges, root, mode, end)
                        count += 1
                        loss = 5 * (cost + alpha - n) - n
                        if loss > best:
                            best = loss
                            example = (t, p, q, root, cost)
        assert best == target
        print(mode, end, best, example)
    print("cases", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    run()
