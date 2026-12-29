"""個別代表の最短距離と、二点の一流入集合での置換を検査する。"""
from itertools import combinations, combinations_with_replacement

from check_projection import bits, board, connected, independent, labels, paid, stage


def marked(adj):
    """無料消去を再出力の直前まで遅らせる。P 内の辺に触れる点だけを記録。"""
    p, h = adj[1], sum(adj) ^ 1
    ends = sum(v for v in bits(p) if adj[v] & p)
    actions = paid(adj)
    layer = [(0, 0)]
    seen = set(layer)
    relaxed = None
    cost = 0
    while layer:
        following = []
        for x, used in layer:
            r = h ^ x
            if all(not adj[v] & r for v in bits(r & ~used)):
                if relaxed is None:
                    relaxed = cost
                if independent(adj, r):
                    return relaxed, cost
            for u, w in actions:
                if u & x != u or w & x & ~p:
                    continue
                state = (x ^ u) | w, used | (w & x & ends)
                if state not in seen:
                    seen.add(state)
                    following.append(state)
        layer = following
        cost += 1
    raise AssertionError('no independent configuration')


def small():
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        total = tested = 0
        for mask in range(1 << len(pairs)):
            g = board(n, [e for i, e in enumerate(pairs) if mask >> i & 1])
            if not connected(g):
                continue
            total += 1
            q, a = marked(g)
            first = [None, None]
            for cost in range(a + 1):
                for counts in combinations_with_replacement(paid(g), cost):
                    tested += 1
                    level = stage(g, counts)
                    for index in range(2):
                        if first[index] is None and level >= index + 2:
                            first[index] = cost
            assert first == [q, a]
        print('small', n, total, tested)


def bag(rows):
    def action(token):
        left, right = token.split('>')
        return (1 << int(left)) if left else 0, sum(1 << int(v) for v in right)
    return tuple(action(token) for token in rows.split())


def bad_cuts(adj, counts, reps):
    assert set(counts) <= set(paid(adj))
    p = adj[1]
    z = a = 0
    for v in bits(sum(adj) ^ 1):
        outflow = sum(u == v for u, _ in counts)
        y = sum(bool(w & v) for _, w in counts) - outflow
        assert y >= 0 and (y <= 1 or v & p)
        if outflow:
            a |= v
        if y == 0:
            z |= v
    assert not (reps & ~p or reps & z)
    assert all(not adj[v] & (z | reps) for v in bits(z))
    r = z | reps
    failures = []
    x = a
    while x:
        entries = sum(not u & x and bool(w & x) for u, w in counts)
        if entries + bool(r & x) < 2:
            failures.append(x)
        x = (x - 1) & a
    return sorted(failures)


def replacements():
    # p=1, u=2, 衝突相手は3で、{3,4}の三手は全例で共通。
    base = '01 03 04 12 13 34 '
    other = bag('>34 3>4 4>3')
    rows = [
        ('02', '>12 1>2 2>1', '>12 1>2 >13', '', []),
        ('25', '>12 1>25 2>1', '>13 1>25 >13', '', []),
        ('05 15 25 16 57', '5>12 1>25 2>16', '5>1 1>25 >16', '>57', []),
        ('25 26 17 08 58', '5>12 1>26 2>17', '>13 5>26 >17', '>58', []),
        ('25 16 07 57', '5>12 1>25 2>16', '>12 >16', '>57', []),
        ('25 26 17 06 56 58', '5>12 1>26 2>17', '>13 5>26 >17',
         '>56 6>58', [96]),
        ('25 16 07 57 58 79', '5>12 1>25 2>16', '>12 >16',
         '>57 5>79 7>58', [160]),
    ]
    for i, (edges, old, new, outside, expected) in enumerate(rows):
        n = 1 + max(int(v) for v in base + edges if v.isdigit())
        g = labels(n, base + edges)
        assert connected(g)
        first = bag(old) + bag(outside) + other
        second = bag(new) + bag(outside) + other
        assert not bad_cuts(g, first, 2 | 8)
        assert len(second) <= len(first)
        assert bad_cuts(g, second, 8) == expected
        print('replace', i, len(first), len(second), expected)


if __name__ == '__main__':
    small()
    replacements()
