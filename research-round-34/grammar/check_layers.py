"""初出の区画、接尾辞順の一括写像、投影の連続片を直接照合する。
接尾辞のソート、区間最小値、照合には小さい入力用の素朴な方法を使う。
"""
from itertools import product
from random import Random


def check(s, ratio, top):
    n = len(s)
    sa = sorted(range(n), key=lambda i: s[i:])
    rank = [0] * n
    for j, i in enumerate(sa):
        rank[i] = j
    lcp = [0]
    for i, j in zip(sa, sa[1:]):
        d = 0
        while max(i, j) + d < n and s[i+d] == s[j+d]:
            d += 1
        lcp.append(d)
    lcp.append(0)
    first, last = {}, {}
    for j, i in enumerate(sa):
        for is_first, limit in ((True, lcp[j]), (False, lcp[j+1])):
            m = 1
            while m <= limit//3:
                m *= ratio
            while m <= min(top, (n-i)//3):
                table = first if is_first else last
                table.setdefault(m, []).append(j)
                m *= ratio
    tables, reps, queries = {}, {}, {}
    m = 1
    counted = 0
    while m <= top:
        w = 3*m
        queries[m] = []
        if 3*w >= n:
            reps[m] = [(0, n)]
            tables[m] = None
        else:
            assert len(first[m]) == len(last[m]) == len(
                {s[i:i+w] for i in range(n-w+1)})
            intervals = []
            spans = [(0, 3*w), (n-3*w, n)]
            blocks = {}
            for a, b in zip(first[m], last[m], strict=True):
                pos = min(sa[a:b+1])
                assert s.index(s[pos:pos+w]) == pos
                if pos < w:
                    k = 0
                elif pos + 2*w > n:
                    k = 1
                else:
                    j = pos//w
                    if j not in blocks:
                        blocks[j] = len(spans)
                        spans.append(((j-1)*w, min(n, (j+2)*w)))
                    k = blocks[j]
                l, r = spans[k]
                assert l <= pos < pos+w <= r
                intervals.append((a, b, k, pos))
            reps[m] = spans
            tables[m] = intervals
            assert (len(spans)-2)*w <= 2*len({s[i:i+2*w] for i in range(n-2*w+1)})
        m *= ratio
    def ask(m, left, right, key):
        assert 0 <= left <= right <= n and right-left <= 3*m
        start = min(left, max(0, n-3*m))
        queries[m].append((rank[start], start, left, right, key))
    for m, spans in reps.items():
        if m == 1:
            continue
        q = m//ratio
        for k, (l, r) in enumerate(spans):
            for j, i in enumerate(range(l, r+1, q)):
                ask(q, max(l, i-q), min(r, i+2*q-1), (m, k, j))
    for i in range(0, n, top):
        ask(top, i, min(n, i+top), (i,))
    maps = {}
    for m, group in queries.items():
        a = 0
        for j, start, l, r, key in sorted(group):
            if tables[m] is None:
                k, shift = 0, 0
            else:
                while tables[m][a][1] < j:
                    a += 1
                left, right, k, pos = tables[m][a]
                assert left <= j <= right
                shift = pos-start
            x, y = reps[m][k]
            assert x <= l+shift <= r+shift <= y
            assert s[l:r] == s[l+shift:r+shift]
            maps[key] = k, shift
            counted += 1
    # Pieces contain integer cuts in the half-open interval [l, r).
    parts = [(i, min(n, i+top), *maps[(i,)]) for i in range(0, n, top)]
    direct = [maps[(i//top*top,)] for i in range(n)]
    m = top
    while m > 1:
        q = m//ratio
        nxt = []
        for l, r, k, off in parts:
            base = reps[m][k][0]
            while l < r:
                j = (l+off-base)//q
                stop = min(r, base+(j+1)*q-off)
                assert stop > l
                p, delta = maps[m, k, j]
                nxt.append((l, stop, p, off+delta))
                l = stop
        assert len(nxt)*q <= 2*len(parts)*q+n
        for i, (k, off) in enumerate(direct):
            j = (i+off-reps[m][k][0])//q
            p, delta = maps[m, k, j]
            direct[i] = p, off+delta
        assert [(p, off) for l, r, p, off in nxt for _ in range(l, r)] == direct
        parts = nxt
        m = q
    return counted


if __name__ == "__main__":
    assert __debug__
    rng = Random(2567)
    small = sum(check(bytes(t), 4, 4)
                for n in range(4, 14) for t in product(range(2), repeat=n))
    print("binary", sum(2**n for n in range(4, 14)), small)
    large = 0
    for n in (257, 515, 1153):
        for p in (1, 5, 27, n):
            word = bytes(rng.randrange(3) for _ in range(p))
            s = (word*((n+p-1)//p))[:n]
            large += check(s, 4, 256)
            large += check(s, 64, 64)
    print("longer", 24, large)
