"""Direct rooted play, with and without U at price A and D at unit price."""
from collections import Counter
from heapq import heappop, heappush
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "lean" / "edge-loss"))
from check_cut_residual import graphs  # Only the list of unlabelled connected graphs.


A = dict(C=0, D=0, L=0, O=1, U=2)
NO_U = {k: v for k, v in A.items() if k != "U"}
M = dict(C=0, D=1, L=1, O=1, U=1)
NO_D = {k: v for k, v in M.items() if k != "D"}


def board(n, edges, root):
    adj = [set() for _ in range(n)]
    forbidden = []
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
        forbidden.append((1 << a) | (1 << b))
    stable = {p for p in range(1 << n) if all((p & e) != e for e in forbidden)}
    alpha = max(p.bit_count() for p in stable)
    x = 1 << root
    eps = int(all(p & x for p in stable if p.bit_count() == alpha))
    moves = {(0, x, "C"), (x, 0, "D")}
    for v in adj[root]:
        moves.add((x | (1 << v), 0, "U"))
        moves.add((x, 1 << v, "L"))
    for j, row in enumerate(adj):
        for i, k in permutations(row, 2):
            moves.add(((1 << i) | (1 << j), 1 << k, "O"))
    return stable, n-alpha, eps, moves


def shortest(n, moves, stable, price):
    allowed = [(a | b, a, price[t]) for a, b, t in moves if t in price]
    full = (1 << n)-1
    dist = {full: 0}
    heap = [(0, full)]
    while heap:
        cost, p = heappop(heap)
        if dist[p] != cost:
            continue
        if p in stable:
            return cost
        for changed, required, length in allowed:
            if p & changed != required:
                continue
            q = p ^ changed
            new = cost + length
            if q not in dist or new < dist[q]:
                dist[q] = new
                heappush(heap, (new, q))
    raise AssertionError("No independent endpoint")


def two_arms(n, edges, root, price, value):
    """Check both projections move by move, then compare actual shortest costs."""
    links = list(edges) + [(n+i, n+j) for i, j in edges] + [(2*n, root), (2*n, n+root)]
    _, tau, _, rules = board(n, edges, root)
    stable, cover, eps, actions = board(2*n+1, links, 2*n)
    assert cover + eps == 2*tau + 1
    weights = {(a, b): price[t] for a, b, t in rules}
    weights[0, 0] = 0
    mask = (1 << n)-1
    for a, b, t in actions:
        total = sum(weights[(a >> d) & mask, (b >> d) & mask] for d in (0, n))
        change = (b >> (2*n)) - (a >> (2*n))
        assert total <= M[t] + (change if price == A else 0)
    assert shortest(2*n+1, actions, stable, M) >= 2*value
    return len(actions)


def audit(n, edges, root):
    stable, tau, eps, moves = board(n, edges, root)
    price = shortest(n, moves, stable, A)
    assert price == shortest(n, moves, stable, NO_U)
    m = shortest(n, moves, stable, M)
    restricted = shortest(n, moves, stable, NO_D)
    assert m <= restricted
    extended = edges + [(root, n)]
    final, cover, _, rules = board(n+1, extended, n)
    assert cover == tau + eps
    assert restricted == shortest(n+1, rules, final, A)
    assert restricted == shortest(n+1, rules, final, NO_U)
    count = 0
    if n <= 4:
        count += two_arms(n, edges, root, M, m)
        count += two_arms(n+1, extended, n, A, restricted)
    return m, restricted, count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    example = [(0, 1), (1, 2), (1, 3), (3, 4)]
    assert audit(5, example, 0)[:2] == (2, 3)
    # The D-free inequality would be false without the correction eps.
    eight = [(0, 1), (1, 2), (0, 3), (2, 3), (3, 4), (4, 5), (5, 6), (5, 7)]
    nine = example + [(4, 5), (4, 7), (7, 8), (8, 6), (6, 4)]
    for n, edges, x in [(8, eight, 7), (9, nine, 0)]:
        assert board(n, edges, x)[1:3] == (3, 1)
        assert audit(n, edges, x)[:2] == (4, 5)
    stats = Counter()
    maximum = {}
    for n, edges in [(1, []), *graphs(7)]:
        stats[n, "boards"] += 1
        for x in range(n):
            original, restricted, checks = audit(n, edges, x)
            stats[n, "roots"] += 1
            stats[n, "strict"] += original < restricted
            stats[n, "projection"] += checks
            maximum[n] = max(maximum.get(n, 0), restricted-original)
    for n in sorted(maximum):
        print(n, stats[n, "boards"], stats[n, "roots"], stats[n, "strict"], maximum[n],
              stats[n, "projection"])
