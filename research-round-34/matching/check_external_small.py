"""外部成分の局所得点と、接続後の全ての指定可能な根を駒配置から確認する。"""

from itertools import combinations, permutations, product

from check_forest_small import bits, exact, operations, restricted


def graphs(n):
    # 全ての頂点置換でのラベルを既出にする。
    names = tuple(1 << i for i in range(n))
    pairs = list(combinations(range(n), 2))
    edge_index = {edge: i for i, edge in enumerate(pairs)}
    seen = set()
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        edges = [edge for i, edge in enumerate(pairs) if mask >> i & 1]
        for perm in permutations(range(n)):
            seen.add(sum(1 << edge_index[tuple(sorted((perm[i], perm[j])))]
                         for i, j in edges))
        g = dict.fromkeys(names, 0)
        for i, j in edges:
            a, b = names[i], names[j]
            g[a] |= b
            g[b] |= a
        reached, rest = 0, 1
        while rest:
            v = rest & -rest
            reached |= v
            rest = (rest | g[v]) & ~reached
        if reached == sum(g):
            yield g


def profiles(g):
    jump, independent = operations(g)
    full = sum(g)
    alpha = max(p.bit_count() for p in range(full + 1) if independent[p])
    f = [0] * (full + 1)
    for p in sorted(range(full + 1), key=int.bit_count):
        if independent[p]:
            f[p] = p.bit_count()
        elif jump[p]:
            f[p] = max(f[q] for q in jump[p])
    values = {}
    rows = []
    for p in g:
        d = f[full ^ p]
        u = max(f[full ^ p ^ q] for q in bits(g[p]))
        c = max(f[full ^ q] for q in bits(g[p]))
        eta = 2 * alpha - min(2 * d + 1, 2 * c + 1, d + u, d + c)
        assert 0 <= eta <= alpha
        values[p] = eta
        sd, su, sc = [5 * (eta - 2 * (alpha - k)) for k in (d, u, c)]
        assert min(sd, sc) >= -5 and min(sd + su, sd + sc) >= 0
        if sd == -5:
            assert min(su, sc) >= 5
            rows.append(0)
        elif sd == 0:
            assert min(su, sc) >= 0
            rows.append(1)
        else:
            assert sd >= 5
            rows.append(2)
    return alpha, values, rows


def check(n, paths):
    cases = boards = roots = 0
    counts = [0] * 3
    low = [100] * 3
    for g in graphs(n):
        cases += 1
        alpha, eta, rows = profiles(g)
        for i in rows:
            counts[i] += 1
        for links in product(range(1, 1 << n), repeat=paths):
            common = sum(g)
            for neighbors in links:
                common &= neighbors
            if not common:
                continue
            for extra in range(paths):
                h = g.copy()
                centers = []
                for j, neighbors in enumerate(links):
                    b = 1 << (n + 3 * j)
                    centers.append(b)
                    h[b] = (2 * b) | (4 * b) | neighbors
                    h[2 * b] = h[4 * b] = b
                    for v in bits(neighbors):
                        h[v] |= b
                if extra:
                    x, y = centers
                    h[x] |= y
                    h[y] |= x
                boards += 1
                moves = operations(h)
                tau = len(h) - (alpha + 2 * paths)
                for x in h:
                    if x in g and not x & common:
                        continue
                    roots += 1
                    kind = 2 if x in g else int(x in centers)
                    best_eta = eta[x] if x in g else min(eta[v] for v in bits(common))
                    allowance = 6 * paths + 5 * best_eta

                    def validate(cost, target):
                        margin = allowance - 10 * (cost - tau)
                        assert margin >= target
                        low[kind] = min(low[kind], margin - target)

                    bounds = [(1, 6, 8), (4, 10, 16), (5, 5, 5)][kind]
                    for s, target in zip((0, 1, -1), bounds):
                        value = exact(h, x, moves, direction=s)
                        assert value % 2 == 0
                        validate(value // 2, target)
                    if kind == 1:
                        validate(restricted(h, x, moves), 4)
    print(paths, n, cases, boards, roots, *counts, *low)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    for size in range(2, 6):
        check(size, 1)
    for size in range(2, 4):
        check(size, 2)
