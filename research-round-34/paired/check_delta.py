"""任意の初期穴での近傍数による下界と、色付き盤での同時回避を検査する。"""

from collections import Counter
from itertools import combinations

from check_signed import components, engine
from check_weighted import bits, boards


def inspect_colors(g):
    full, adj, alpha, ends = engine(g)
    size = int.bit_count
    eligible = sum(x for x in bits(full) if all(size(c & adj[x]) == 1
                                               for c in components(full ^ x, adj)))
    checks = 0
    for b in range(full+1):
        if b & ~eligible:
            continue
        good = full ^ b
        for x in range(1, full+1):
            if size(x) < 2 or alpha(good & ~x) != alpha(good):
                continue
            score = max(size(p & good) for p in ends(full ^ x))
            assert 2*score >= alpha(good)-size(b)-size(x)+2
            checks += 1
    return checks


def inspect(g, star=False):
    n = len(g)
    size = int.bit_count
    full = (1 << n)-1
    adj = dict(zip(bits(full), g))
    # 駒の少ない順に全ての跳躍の後を比べる。全点占有は初期穴にならない。
    best = {}
    for p in sorted(range(full), key=size):
        best[p] = max((best[p ^ a ^ b ^ c] for b in bits(p)
                       for a in bits(adj[b] & p) for c in bits(adj[b] & ~p)),
                      default=size(p))
    f = {x: best[full ^ x] for x in range(1, full+1)}

    candidates = {}
    for a in range(full+1):
        neighbors = 0
        for v in bits(a):
            neighbors |= adj[v]
        if not a & neighbors:
            candidates[a] = size(a)-2*size(neighbors)
    alpha = max(map(size, candidates))
    delta = max(candidates.values())
    tally = Counter()
    tally["positive"] = int(delta > 0)
    restricted = {}
    for x, value in f.items():
        k = size(x)
        d = max(score for a, score in candidates.items() if size(a & x) <= 1)
        restricted[x] = d
        assert d >= max(0, delta-k+1)
        assert 2*value >= alpha+d-max(1, k-1), (g,x,value,alpha,d)
        remaining = max(size(a) for a in candidates if not a & x)
        assert d >= delta-max(0, alpha-remaining-1)
        if k >= 2:
            assert 2*value >= remaining+delta-k+2
        tally["holes"] += 1
        tally["gain"] += int(d > 0)
        if star and not x & 1 and 2 <= k <= n-2:
            assert value == n-1-k
            assert 2*value == alpha+d-k+1 == alpha+delta-2*k+2
            assert 2*value == remaining+delta-k+2
    for x, y in combinations(bits(full), 2):
        z = x | y
        d = restricted[z]
        assert f[z]+min(f[x], f[y]) >= alpha+d
        assert f[x]+f[y] >= alpha+delta-1
        if adj[x] & y or adj[x] & adj[y]:
            assert f[x]+f[y] >= alpha+delta
        if adj[x] & y:
            assert d == delta
            tally["edge"] += 1
        elif d < delta:
            tally["loss"] += 1
        if star and not z & 1:
            assert d == delta-1 and f[x]+f[z] == alpha+d
    return tally


if __name__ == "__main__":
    assert __debug__
    for order, graphs in boards(7):
        row = Counter()
        for graph in graphs:
            row.update(inspect(graph))
            row["avoid"] += inspect_colors(graph)
        keys = ("positive", "holes", "gain", "edge", "loss", "avoid")
        print(order, len(graphs), *(row[k] for k in keys))
    for order in range(4, 12):
        inspect(((1 << order)-2,)+(1,)*(order-1), star=True)
    print("stars: 3..10 leaves")
