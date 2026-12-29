"""小盤の原規則と、根を除いた有料回数の判定を別に実装して照合する。"""
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement, product


def bits(mask):
    while mask:
        yield mask & -mask
        mask ^= mask & -mask


def board(n, edges):
    adj = {1 << i: 0 for i in range(n)}
    for i, j in edges:
        adj[1 << i] |= 1 << j
        adj[1 << j] |= 1 << i
    return adj


def connected(adj):
    seen = 1
    while True:
        old = seen
        for v in bits(old):
            seen |= adj[v]
        if seen == old:
            return seen == sum(adj)


def independent(adj, pegs):
    return all(not adj[v] & pegs for v in bits(pegs))


def original(adj, s):
    """駒集合 s から全合法手を返す。根は頂点番号 0、マスク 1。"""
    for middle in bits(s):
        for start in bits(adj[middle] & s):
            for end in bits(adj[middle] & ~s):
                yield 'O', s ^ start ^ middle ^ end
    if s & 1:
        yield 'D', s ^ 1
        for p in bits(adj[1]):
            yield ('U' if p & s else 'L'), s ^ 1 ^ p
    else:
        yield 'C', s | 1


def distances(adj, prices):
    full = sum(adj)
    dist = {full: 0}
    todo = [(0, full)]
    while todo:
        d, s = heappop(todo)
        if d != dist[s]:
            continue
        for label, t in original(adj, s):
            if label not in prices:
                continue
            e = d + prices[label]
            if t not in dist or e < dist[t]:
                dist[t] = e
                heappush(todo, (e, t))
    return dist


def paid(adj):
    """駒の遷移を参照せず、穴の入力と出力のマスクを作る。"""
    p = adj[1]
    h = sum(adj) ^ 1
    types = set()
    for v in bits(h):
        for w in bits(adj[v] & h):
            if v & p:
                types.add((0, v | w))
            for u in bits(adj[v] & h & ~w):
                types.add((u, v | w))
        if v & p:
            for u in bits((p | adj[v]) & h & ~v):
                types.add((u, v))
    return sorted(types)


def projected(adj, types):
    dist = {0: 0}
    todo = [(0, 0)]
    moves = [(u, w, 1) for u, w in types] + [(u, 0, 0) for u in bits(adj[1])]
    while todo:
        d, s = heappop(todo)
        if d != dist[s]:
            continue
        for u, w, k in moves:
            if u & s == u and not (w & s):
                t = s ^ u ^ w
                if t not in dist or d + k < dist[t]:
                    dist[t] = d + k
                    heappush(todo, (d + k, t))
    return dist


def direct(adj, counts):
    """指定された O の全使用と無料手を、元の盤の駒で調べる。U は使わない。"""
    todo = [(sum(adj), counts)]
    seen = set(todo)
    while todo:
        s, left = todo.pop()
        if not left and independent(adj, s):
            return True
        for label, t in original(adj, s):
            if label == 'U':
                continue
            rest = left
            if label == 'O':
                action = t & ~s & ~1, s & ~t & ~1
                if action not in left:
                    continue
                i = left.index(action)
                rest = left[:i] + left[i + 1:]
            if (t, rest) not in seen:
                seen.add((t, rest))
                todo.append((t, rest))
    return False


def stage(adj, counts):
    """開放した条件を順に戻す。0 収支、1 正流入、2 個別候補、3 同時選択。"""
    p = adj[1]
    y = {v: 0 for v in adj if v != 1}
    active = 0
    for u, w in counts:
        if u:
            y[u] -= 1
            active |= u
        for v in bits(w):
            y[v] += 1
    if any(k < 0 or (k > 1 and not v & p) for v, k in y.items()):
        return -1
    forced = sum(v for v, k in y.items() if k == 0)
    if not independent(adj, forced):
        return -1
    available = p
    for v in bits(forced):
        available &= ~adj[v]
    singles = set()
    x = active
    while x:
        e = sum(1 for u, w in counts if not (u & x) and w & x)
        if not e:
            return 0
        if e == 1 and not x & forced:
            singles.add(x)
        x = (x - 1) & active
    minimal = [x for x in singles if not any(z != x and z & x == z for z in singles)]
    assert all(not a & b for a, b in combinations(minimal, 2))
    choices = [tuple(bits(x & available)) for x in minimal]
    if not all(choices):
        return 1
    if not any(independent(adj, forced | sum(choice)) for choice in product(*choices)):
        return 2
    return 3


def verify(adj):
    full = sum(adj)
    tau = len(adj) - max(s.bit_count() for s in range(full + 1) if independent(adj, s))
    prices = [dict(O=1, D=1, U=1, L=1, C=0), dict(O=1, U=1, L=1, C=0),
              dict(O=1, D=0, U=2, L=0, C=0), dict(O=1, D=0, L=0, C=0)]
    dist = [distances(adj, price) for price in prices]
    m, minus, a, no_u = (min(d for s, d in ds.items() if independent(adj, s)) for ds in dist)
    assert m <= minus <= m + 1 and a == no_u
    types = paid(adj)
    holes = projected(adj, types)
    for s in range(full + 1):
        assert holes.get((full ^ s) & ~1) == dist[3].get(s)
    opt = [None] * 4
    examined = 0
    for q in range(a + 1):
        for counts in combinations_with_replacement(types, q):
            examined += 1
            k = stage(adj, counts)
            assert direct(adj, counts) == (k == 3)
            for j in range(k + 1):
                if opt[j] is None:
                    opt[j] = q
    assert opt[3] == a
    return examined, opt, (tau, m, minus, a)


def labels(n, rows):
    pairs = [(int(pair[0]), int(pair[1])) for pair in rows.split()]
    return board(n, pairs)


def small():
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        total = examined = 0
        for mask in range(1 << len(pairs)):
            adj = board(n, [pair for i, pair in enumerate(pairs) if mask >> i & 1])
            if connected(adj):
                total += 1
                k, opt, _ = verify(adj)
                examined += k
                assert len(set(opt)) == 1
        print('small', n, total, examined)


def examples():
    adj = labels(6, '05 13 14 15 23 24')
    cases = verify(adj)
    assert cases[1:] == ([2, 3, 3, 3], (3, 3, 3, 3))
    print('square', *cases)
    a = (0, 6), (2, 4), (4, 2)
    b = (0, 24), (8, 16), (16, 8)
    for expected, (g, counts) in enumerate((
            (labels(3, '01 02'), a[1:]),
            (labels(4, '01 02 12 13 23'), a),
            (board(5, combinations(range(5), 2)), a + b),
            (labels(3, '01 02 12'), a))):
        assert set(counts) <= set(paid(g))
        assert stage(g, counts) == expected
        assert direct(g, counts) == (expected == 3)
        print('fixed', len(g), len(counts), expected)


if __name__ == '__main__':
    small()
    examples()
