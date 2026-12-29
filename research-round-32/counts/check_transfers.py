"""Transfers.md の小規模な完全探索。Python 3.12、標準ライブラリのみ。"""

from itertools import permutations, product


def reach(n, pairs):
    """零歩を含む到達関係の行をビット集合にする。"""
    rows = [1 << v for v in range(n)]
    for u, v in pairs:
        rows[u] |= 1 << v
    for w in range(n):
        for u in range(n):
            if rows[u] >> w & 1:
                rows[u] |= rows[w]
    return rows


def strong(n, moves):
    return min(reach(n, ((u, v) for u, v, _, _ in moves))) == (1 << n) - 1


def steps(state, moves):
    for u, v, a, b in moves:
        if state[u] >= a:
            updated = list(state)
            updated[u] -= a
            updated[v] += b
            yield tuple(updated)


def states(total):
    return [(x, y, total - x - y)
            for x in range(total + 1) for y in range(total - x + 1)]


def all_pairs(points, moves):
    loc = {s: i for i, s in enumerate(points)}
    return reach(len(points), ((i, loc[t]) for i, s in enumerate(points)
                               for t in steps(s, moves)))


def residues(moves):
    """三点の全域木では、各辺に対し反対側の辺に触れない一点を見る。"""
    tree = []
    for u, v, q, _ in sorted(moves, key=lambda m: m[2]):
        if not tree or tree[0][0] != {u, v}:
            tree.append(({u, v}, q))
        if len(tree) == 2:
            break
    (a, q), (b, r) = tree
    i, = a - b
    j, = b - a
    return lambda s: (s[i] % q, s[j] % r)


def gather(s, paths, d):
    return max(s[w] % d + d * sum(s[v] // d for v in range(3)
                                  if paths[v] >> w & 1) for w in range(3))


def check_reserve():
    counts = [0, 0, 0]
    total_pairs = reachable_pairs = gather_cases = 0
    for amounts in product((0, 1, 2, 4), repeat=6):
        moves = [(u, v, d, d) for (u, v), d in zip(permutations(range(3), 2),
                                                  amounts) if d]
        if not strong(3, moves):
            continue
        top = max(amounts)
        low = [m for m in moves if m[2] < top]
        levels = {m[2] for m in moves}
        counts[len(levels) - 1] += 1
        residue = residues(moves)
        if len(levels) == 2:
            paths = reach(3, ((u, v) for u, v, _, _ in low))
        for b in range(6):
            pts = states(b)
            actual = all_pairs(pts, moves)
            basic = all_pairs(pts, low)
            rich = sum(1 << i for i, s in enumerate(pts) if max(s) >= top)
            from_rich = 0
            for i, row in enumerate(basic):
                if rich >> i & 1:
                    from_rich |= row
            masks = {}
            for i, s in enumerate(pts):
                masks[residue(s)] = masks.get(residue(s), 0) | (1 << i)
            for i, s in enumerate(pts):
                predicted = basic[i]
                if basic[i] & rich:
                    predicted |= from_rich & masks[residue(s)]
                assert actual[i] == predicted, (moves, s, actual[i], predicted)
                total_pairs += len(pts)
                reachable_pairs += actual[i].bit_count()
                if len(levels) == 2:
                    brute = max(max(t) for j, t in enumerate(pts) if basic[i] >> j & 1)
                    assert brute == gather(s, paths, min(levels))
                    gather_cases += 1
    print("reserve", *counts, total_pairs, reachable_pairs, gather_cases)


def matching(k, triples):
    return any(all((x, ys[x], zs[x]) in triples for x in range(k))
               for ys in permutations(range(k)) for zs in permutations(range(k)))


def instance(k, triples, mode):
    """第5節の二例と第6節を実際の手に直す。点は X,Y,Z,D の順に並べる。"""
    c = 4*k + 2*len(triples)
    w = c + 1
    m = 4*k
    old = []
    for i, (x, y, z) in enumerate(triples):
        a, b = 4*k + 2*i, 4*k + 2*i + 1
        old.extend(((x, a, 1), (y+k, a, 1), (a, b, 2),
                    (b, z+2*k, 1), (b, x+3*k, 1)))
    if mode == 0:
        return ([(u, v, q, q) for u, v, q in old],
                (1,)*(2*k) + (0,)*(c-2*k),
                (0,)*(2*k) + (1,)*(2*k) + (0,)*(c-4*k))
    old.extend((v, c, 2) for v in range(2*k, 4*k))
    if mode == 1:
        moves = [(u, v, q, q) for u, v, q in old] + [(c, w, m, m)]
        moves.extend((w, v, m, m) for v in range(c+1))
        return moves, (1,)*m + (0,)*(w+1-m), (0,)*w + (m,)
    assert mode == 2
    weights = [2]*(c+1) + [2*m]
    moves = []
    for u, v, q in old:
        p = len(weights)
        weights.append(q*q)
        moves.extend(((u, p, q, 2//q), (p, v, 2//q, q)))
    u = c
    for i in range(1, m.bit_length()-1):
        v = len(weights)
        weights.append(2 << i)
        moves.append((u, v, 2, 1))
        u = v
    moves.append((u, w, 2, 1))
    for destination in range(c+1):
        u = w
        for i in range(1, m.bit_length()-1):
            v = len(weights)
            weights.append((2*m) >> i)
            moves.append((u, v, 1, 2))
            u = v
        moves.append((u, destination, 1, 2))
    n = len(weights)
    assert min(weights) == 1 and max(weights) <= n
    assert all(a*b == 2 and a*weights[u] == b*weights[v] for u, v, a, b in moves)
    return moves, (1,)*m + (0,)*(n-m), (0,)*w + (1,) + (0,)*(n-w-1)


def direct(moves, s, t):
    todo, seen = [s], {s}
    while todo:
        for u in steps(todo.pop(), moves):
            if u == t:
                return True, len(seen)
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return False, len(seen)


def check_reductions(k):
    cases = yes = 0
    worst = [0, 0, 0]
    universe = list(product(range(k), repeat=3))
    for mask in range(1 << len(universe)):
        triples = [f for i, f in enumerate(universe) if mask >> i & 1]
        if any(len({f[i] for f in triples}) < k for i in range(3)):
            continue
        answer = matching(k, triples)
        cases += 1
        yes += answer
        for mode in range(3):
            moves, s, t = instance(k, triples, mode)
            assert mode == 0 or strong(len(s), moves)
            ok, visited = direct(moves, s, t)
            assert answer == ok, (mode, triples, answer)
            worst[mode] = max(worst[mode], visited)
    print("matching", k, cases, yes, *worst)


if __name__ == "__main__":
    check_reserve()
    check_reductions(1)
    check_reductions(2)
