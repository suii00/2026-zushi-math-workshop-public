"""問題13。局所の二価格と、枝を束ねた盤での手順を照合する。"""
from itertools import product

from check_projection import distances, independent, labels, original


K = '06 18 23 28 34 46 47 58'
GRAPHS = {'K': (9, K), 'G': (9, K + ' 17'), 'S': (5, '01 12 23 34 14')}
H = dict(C=0, D=1, O=1, U=1, L=1)
A = dict(C=0, D=0, O=1, U=2, L=0)


def local():
    for name, (n, edges) in GRAPHS.items():
        adj = labels(n, edges)
        terminal = {s for s in range(1 << n) if independent(adj, s)}
        alpha = max(s.bit_count() for s in terminal)
        optional = any(s.bit_count() == alpha and not s & 1 for s in terminal)
        h, a = (distances(adj, price) for price in (H, A))
        m, b = (min(cost for s, cost in d.items() if s in terminal) for d in (h, a))

        # h 最小の全手順について、O 以外の語、終点の根の占有、実際の価格 A を残す。
        def walk(s, word, cost):
            if s in terminal:
                yield word, s & 1, cost
            for k, t in original(adj, s):
                if h[s] + H[k] == h[t] <= m:
                    yield from walk(t, word + (k if k != 'O' else ''), cost + A[k])

        records = set(walk(sum(adj), '', 0))
        assert records
        if name == 'K':
            assert (alpha, optional, m, b) == (5, True, 3, 4)
            assert records == {('U', 0, 4)}
        else:
            assert (alpha, optional, m, b) == (
                (5, False, 5, 4) if name == 'G' else (3, False, 3, 2))
            assert ('D', 1, b) in records
            assert all(p or c > b for _, p, c in records)
            assert all(('L' not in w and 'D' not in w) or (w, p) == ('D', 1)
                       for w, p, _ in records)
        print(name, alpha, int(optional), m, b, len(records))


def run(t, j, s, price):
    # 組み上げた全盤で、最短路の遷移生成器を呼ばずに手を検査する。
    names = ['K'] * (t - j) + ['G'] * j + ['S'] * s
    edges = set()
    base = {}
    end = 1
    for name in names:
        n, pairs = GRAPHS[name]
        base[end] = name
        edges.add((0, end))
        for ab in pairs.split():
            u, v = map(int, ab)
            edges.add((end + u, end + v))
        end += n
    assert end == 1 + 9 * t + 5 * s
    pegs = set(range(end))
    cost = 0

    def edge(i, k):
        return (i, k) in edges or (k, i) in edges

    def jump(i, k, l):
        nonlocal cost
        assert i in pegs and k in pegs and l not in pegs
        assert edge(i, k) and edge(k, l)
        pegs.remove(i)
        pegs.remove(k)
        pegs.add(l)
        cost += price['O']

    def root(k, p=None):
        nonlocal cost
        cost += price[k]
        assert (0 in pegs) == (k != 'C')
        pegs.symmetric_difference_update({0})
        if k in 'UL':
            assert edge(0, p) and (p in pegs) == (k == 'U')
            pegs.symmetric_difference_update({p})

    def solve(p, first):
        if first == 'U':
            jump(p + (1 if base[p] == 'S' else 6), p, 0)
            inner = {'K': '346 823', 'G': '346 823 174 347', 'S': '321 143'}
        else:
            root('U', p)
            inner = {'G': '460 174 347 823', 'S': '210 432'}
        for abc in inner[base[p]].split():
            jump(*(p + int(a) for a in abc))

    def pair(p, q):
        solve(p, 'D')
        solve(q, 'U')

    plain = [p for p in base if base[p] == 'K']
    extra = [p for p in base if base[p] != 'K']
    n, e = len(plain), len(extra)
    if price is A:
        for p in base:
            root('D')
            solve(p, 'U')
        root('D')
    elif e > n:
        for p, q in zip(extra, plain):
            pair(p, q)
        for p in extra[n:]:
            if 0 not in pegs:
                root('C')
            solve(p, 'D')
    elif n < 2 * e:
        for p, q in zip(extra, plain):
            pair(p, q)
        for p, q in zip(extra, plain[e:]):
            root('U', p)
            solve(q, 'U')
        root('U', extra[n - e])
    elif e:
        for p, q in zip(extra, plain):
            pair(p, q)
        # 余る K ごとに、既に解いた根の駒を直前の空の根へ渡す。
        active, prev = extra[0], plain[0]
        for q in plain[2 * e:]:
            jump(active, 0, prev)
            active, prev = prev, q
            solve(q, 'U')
        for p, q in zip([active] + extra[1:], plain[e:2 * e], strict=True):
            root('U', p)
            solve(q, 'U')
    elif n >= 2:
        root('U', plain[0])
        solve(plain[-1], 'U')
        for i in range(1, n - 1):
            jump(plain[i], 0, plain[i - 1])
            solve(plain[i - 1], 'U')
        root('L', plain[-2])
        solve(plain[-2], 'U')
    elif n:
        if 'D' in price:
            root('D')
        else:
            root('U', plain[0])
            root('C')
            root('L', plain[0])
        solve(plain[0], 'U')
    assert all(i not in pegs or k not in pegs for i, k in edges)
    goal = 3 * t + 2 * j + 3 * s
    if price is not A:
        goal += max(0, n - e + int(n < 2 * e))
        goal += int('D' not in price and (n, e) == (1, 0))
    assert cost == goal, (t, j, s, price, cost, goal)


if __name__ == '__main__':
    local()
    count = 0
    minus = {k: v for k, v in H.items() if k != 'D'}
    for t, s in product(range(11), repeat=2):
        for j in range(t + 1):
            for price in H, minus, A:
                run(t, j, s, price)
                count += 1
    k = labels(10, '01 17 29 34 39 45 57 58 69')
    assert min(c for u, c in distances(k, minus).items() if independent(k, u)) == 5
    print('sequences', count)
