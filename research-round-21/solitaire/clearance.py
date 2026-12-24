"""核の外の駒を順に取り除く再帰手順の有限検査。Python 3.12、標準ライブラリのみ。

核は完全グラフから完全マッチングを除いたグラフで、核の外には森を付ける。
初期配置は独立集合の補集合に限定せず、各手の合法性と手数を調べる。
漸近的な十分条件や核だけになった後の手順はこの検査の対象外とする。
"""

from functools import cache
from itertools import islice, product
from random import Random


N = 32768


@cache
def budget(depth):
    if depth == 0:
        return 2
    if depth == 1:
        return 5
    return budget(depth - 1) + budget(depth - 2) + 2


def scan(bits):
    """集合を非負整数で表し、要素を昇順に返す。"""
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def run(parents, exterior, initial_holes):
    parent = dict(enumerate(parents, N))
    depth = {}
    for x, p in parent.items():
        depth[x] = 1 if p < N else depth[p] + 1

    def adjacent(x, y):
        if x < N and y < N:
            return x != y and (x ^ 1) != y
        return parent.get(x) == y or parent.get(y) == x

    holes = sum(1 << k for k in initial_holes)
    core = (1 << N) - 1 - holes
    exterior = list(exterior)
    initial = holes.bit_count() + exterior.count(0)
    jumps = refills = 0

    def occupied(x):
        return (core >> x) & 1 if x < N else exterior[x - N]

    def play(x, y, z, protected=None):
        nonlocal core, holes, jumps
        assert len({x, y, z}) == 3 and protected not in (x, y, z)
        assert adjacent(x, y) and adjacent(y, z)
        assert occupied(x) and occupied(y) and not occupied(z)
        for u in (x, y, z):
            if u < N:
                core ^= 1 << u
                holes ^= 1 << u
            else:
                exterior[u - N] ^= 1
        jumps += 1

    def replenish():
        nonlocal refills
        h = next(scan(holes))
        p = next(x for x in scan(core) if adjacent(x, h))
        q = next(x for x in scan(core) if adjacent(x, h) and adjacent(x, p))
        play(q, p, h)
        refills += 1

    if not holes:
        x = next(u for u in parent if not occupied(u) and depth[u] == 1)
        p = parent[x]
        play(p + 2, p, x)
    while holes.bit_count() < 6:
        replenish()
    assert jumps <= 6

    def set_core(x, target, protected):
        if target:
            u = next(i for i in scan(core) if i != protected and adjacent(i, x))
            w = next(
                i for i in scan(core)
                if i != protected and adjacent(i, x) and adjacent(i, u)
            )
            play(w, u, x, protected)
        else:
            h = next(i for i in scan(holes) if i != protected)
            # この核では各点の非隣接点は自分以外に一つなので候補は4点で足りる。
            candidates = (i for i in scan(core) if i != protected and adjacent(x, i))
            group = list(islice(candidates, 4))
            v = next(
                i for i in scan(core)
                if i not in group and i != protected and i != x and adjacent(h, i)
            )
            u = next(i for i in group if adjacent(i, v))
            w = next(i for i in group if adjacent(i, u))
            play(u, v, h, protected)
            play(x, w, u, protected)

    def set_bit(x, target, protected=None):
        if occupied(x) == target:
            return
        start = jumps
        if x < N:
            set_core(x, target, protected)
        else:
            p = parent[x]
            g = parent[p] if p >= N else p + 2
            set_bit(p, 1)
            set_bit(g, target, p if p < N else None)
            assert occupied(p) and occupied(g) == target
            if target:
                play(g, p, x)
            else:
                play(x, p, g)
            if holes.bit_count() < 6:
                assert depth[x] == 2 and not target
                replenish()
        assert occupied(x) == target and holes.bit_count() >= 6
        assert jumps - start <= budget(depth.get(x, 0))

    for x in sorted(parent, key=depth.get, reverse=True):
        set_bit(x, 0)
    assert not any(exterior)
    assert initial + jumps == holes.bit_count() + len(exterior)
    deep = sorted(d for d in depth.values() if d >= 2)
    assert all(d <= i + 1 for i, d in enumerate(deep, 1))
    assert jumps <= 6 + sum(budget(d) for d in depth.values())
    return jumps, refills


def cases():
    # 道では全占有パターンと、核に穴がない場合を含む複数の初期穴を試す。
    for t in range(1, 11):
        parents = [0] + list(range(N, N + t - 1))
        for exterior in product((0, 1), repeat=t):
            for holes in (([0], [2], []) if exterior[0] == 0 else ([0], [2])):
                yield parents, exterior, holes

    rng = Random(2601)
    for i in range(120):
        t = 18
        parents = [rng.randrange(4)]
        for j in range(1, t):
            if rng.random() < 0.85:
                parents.append(N + j - 1)
            else:
                parents.append(rng.choice([rng.randrange(4), N + rng.randrange(j)]))
        exterior = [rng.randrange(2) for _ in range(t)]
        if i % 3 == 0:
            exterior[0] = 0
            holes = []
        else:
            holes = rng.sample(range(32), rng.randrange(1, 8))
        yield parents, exterior, holes


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    count = total = replacements = peak = 0
    for case in cases():
        jumps, refills = run(*case)
        count += 1
        total += jumps
        replacements += refills
        peak = max(peak, jumps)
    assert (count, total, replacements, peak) == (5235, 387372, 24998, 7024)
    print(f"{count} cases, {total} jumps, {replacements} refills incl. setup, peak {peak}")
