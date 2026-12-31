"""Finite checks of representative covers, grid projections and periodic obstructions."""
from bisect import bisect_left
from itertools import product
from math import isqrt


def small_covers():
    total = 0
    for n in range(1, 14):
        for tup in product(range(2), repeat=n):
            s = bytes(tup)
            for width in range(1, n // 3 + 1):
                words = {s[i:i + width] for i in range(n - width + 1)}
                reps = [s[:3 * width], s[-3 * width:]]
                occupied = set()
                for word in sorted(words):
                    i = s.index(word)
                    if i < width or i + 2 * width > n:
                        continue
                    windows = {s[t:t + 2 * width] for t in range(i - width, i + 1)}
                    assert len(windows) == width + 1
                    if occupied.isdisjoint(windows):
                        occupied.update(windows)
                        reps.append(s[i - width:i + 2 * width])
                assert all(any(word in rep for rep in reps) for word in words)
                total += 1
    return total


def phase():
    tested = 0
    for B in (1, 2, 5):
        for m, sigma in ((1, 2), (2, 2), (3, 4), (4, 2), (4, 7)):
            D, h = 512, 64
            p = h - B - 1
            r = 0
            while sigma ** r < m:
                r += 1
            tags = []
            for i in range(m):
                code = bytes(i // sigma**j % sigma for j in reversed(range(r)))
                tag = (bytes([1]) + code + bytes([1])) if m > 1 else bytes([1])
                tags.append(tag.ljust(p, bytes(1)))
            assert len({(w + w)[i:i+p] for w in tags for i in range(p)}) == m*p
            tail = bytes(sorted(set(range(sigma)) - set(b"".join(tags))))
            x, y = divmod(D*h - len(tail), m)
            s = b"".join((w*(x//p + 2))[:x+(i < y)] for i, w in enumerate(tags)) + tail
            assert len(s) == D*h and len(set(s)) == sigma
            C = 2 if m == 1 else 5*m + sigma
            for k in range(1, p+1):
                assert len({s[i:i+k] for i in range(len(s)-k+1)}) <= C*k
            assert m*p + (m-1)*p + len(tail) <= C*p
            sizes = {D*h}
            while min(sizes) > h+B:
                sizes = {i for t in sizes for i in range((t-B+1)//2, (t+B)//2+1)}
            assert min(sizes) > p and max(sizes) <= p + 2*B+2
            take = min(D//(4*m), p//(2*B+2))
            assert x//max(sizes) - 2 >= take
            # All possible returns to phase zero after fewer than take steps.
            residues = {0}
            for _ in range(take-1):
                residues = {(i+t) % p for i in residues for t in sizes}
                assert 0 not in residues
            tested += 1
    return tested


# theta=1/2, R=64, eta=1/8. Increase eta to see nontrivial shifts on small inputs.
R = 64


def radius(M):
    return isqrt(M)//8


def image(T, q, index, target):
    a = max(0, (index-1)*q)
    b = min(len(T), (index+2)*q-1)
    offset = target.index(T[a:b]) - a
    return a, b, offset


def verify(unit, N):
    S = (unit * (N // len(unit) + 1))[:N]
    scales = [1]
    while scales[-1]*R <= N:
        scales.append(scales[-1]*R)
    top = scales[-1]
    reps = {M: S[:max(9*M, 3*M+len(unit))] for M in scales}
    reps[top] = S
    maps, grids, links = {}, {1: list(range(len(reps[1])+1))}, {}
    for M in scales[1:]:
        q = M//R
        T = reps[M]
        n = len(T)
        maps[M] = [image(T, q, i, reps[q]) for i in range(n//q+1)]
        g, edge = [], {}
        for z in range(n+1):
            i = z//q
            a, b, offset = maps[M][i]
            c = max(radius(q), min(n-radius(q), z))
            j = bisect_left(grids[q], c+offset-radius(q))
            u = grids[q][j] - offset
            assert a <= u <= b and abs(u-z) <= 2*radius(q)
            if not g or 2*(u-g[-1]) >= radius(M):
                g.append(u)
                edge[u] = (i, u+offset)
        assert g[0] <= radius(M) and n-g[-1] <= radius(M)
        assert all(1 <= v-u <= 2*radius(M) for u,v in zip(g, g[1:]))
        grids[M], links[M] = g, edge

    def cut(z, M):
        t, c, route = top, z, {}
        while t > M:
            i = c//(t//R)
            route[t] = i
            c += maps[t][i][2]
            t //= R
        g = grids[M]
        j = bisect_left(g, c-radius(M))
        v = g[j]
        assert abs(v-c) <= radius(M)
        u = z + v - c
        t = M
        while t > 1:
            route[t], v = links[t][v]
            t //= R
        w = u
        for t in reversed(scales[1:]):
            a, b, shift = maps[t][route[t]]
            assert a <= w <= b
            if t <= M:
                assert w in links[t]
            w += shift
        assert w == v
        return u, route

    rows = [(0, N, None, None)]
    depth = moves = forks = total = 0
    while N >= (4 << depth):
        M = max(t for t in scales if (t << depth) <= N)
        new = []
        for lo, hi, left, right in rows:
            z = (lo+hi)//2
            mid, path = cut(z, M)
            assert lo < mid < hi and (2*mid-lo-hi)**2 <= hi-lo
            moves += z != mid
            total += 1
            for x,y,l,r in ((lo,mid,left,path), (mid,hi,path,right)):
                if l and r:
                    t, a, b = top, x, y
                    while t > M and l[t] == r[t]:
                        shift = maps[t][l[t]][2]
                        a, b = a+shift, b+shift
                        t //= R
                    assert 0 <= a < b <= len(reps[t]) and S[x:y] == reps[t][a:b]
                    forks += t > M
                new.append((x,y,l,r))
        depth += 1
        rows = new
    assert moves and forks
    return N, total, moves, forks


if __name__ == "__main__":
    print("covers", small_covers(), "phase", phase())
    for w, n in ((b"010011011", 315137), (b"0"*112+b"1", 122889)):
        print("grids", *verify(w, n))
