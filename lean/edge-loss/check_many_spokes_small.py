"""Check the common centre directly, and a failure of the marking condition."""
from functools import cache
from itertools import combinations


def bits(m):
    while m:
        i = m & -m
        yield i
        m -= i


def check_board(t, size, add_edges, threshold):
    # The centre is 0. Pair i has endpoints 2i+1, 2i+2.
    adj = {1 << i: 0 for i in range(size)}

    def edge(a, b):
        adj[1 << a] |= 1 << b
        adj[1 << b] |= 1 << a

    pairs = [(2*i+1, 2*i+2) for i in range(t)]
    for a, b in pairs:
        edge(0, a)
        edge(a, b)
    add_edges(edge)
    full = (1 << size)-1
    h = full-sum((1 << a)+(1 << b) for a, b in pairs)

    @cache
    def numbers(m):
        if not m:
            return 0, 0
        i = next(bits(m))
        a, v = numbers(m-i)
        a = max(a, 1+numbers((m-i) & ~adj[i])[0])
        for j in bits(m & adj[i]):
            v = max(v, 1+numbers(m-i-j)[1])
        return a, v

    k, matching = numbers(full)
    assert size-k-matching == t
    assert numbers(h) == (k, size-2*t-k)
    supports = []
    for subset in combinations(bits(h), k):
        if numbers(sum(subset))[1] == 0:
            supports.append(sum(subset))
    near = [((1 << a), (1 << b)) for a, b in pairs]
    assert all(not adj[x] & y for i, j in combinations(near, 2) for x in i for y in j)
    apart = all(not (adj[x] & adj[y] & ~1) for i, j in combinations(near, 2)
                for x in i for y in j)
    assert apart == threshold

    @cache
    def marked(r, pool):
        if r == t:
            return 0
        a, b = near[r]
        best = marked(r+1, pool)
        for i in bits(adj[a] & pool):
            for j in bits(adj[b] & pool):
                best = max(best, 1+marked(r+1, pool & ~(i | j)))
        return best

    count = max(marked(0, m & ~1) for m in supports if m & 1)
    if not apart:
        assert len(supports) == 1 and count == 2
    else:
        assert count >= t-1

    jumps = [(i+j, z) for j in adj for i in bits(adj[j]) for z in bits(adj[j]-i)]

    @cache
    def end(m):
        return max((end(m-p+z) for p, z in jumps if m & (p+z) == p),
                   default=m.bit_count())

    f = max(end(full-i) for i in bits(full))
    assert 2*f >= k
    return size, k, matching, f, count


def separated(t, matched):
    def build(edge):
        for i in range(t-1):
            for a, b in combinations((2*i+1, 2*i+2, 2*t+1+2*i, 2*t+2+2*i), 2):
                edge(a, b)
        edge(0, 2*t)
        if matched:
            for p in (0, 2*t-1, 2*t):
                edge(p, 4*t-1)
            for i in range(t-1):
                edge(2*t+2+2*i, 4*t-1)
    return check_board(t, 4*t-1+int(matched), build, True)


def shared():
    def build(edge):
        for i in range(13, 18):
            for j in (0, 9, 10, 11, 12, *range(13, i)):
                edge(i, j)
        for a, x, y in ((1, 9, 10), (5, 11, 12)):
            edge(a, x)
            edge(a+1, y)
            for i in (a+2, a+3):
                edge(i, x)
                edge(i, y)
    return check_board(4, 18, build, False)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for t in (3, 4):
        for matched in (False, True):
            print(t, matched, separated(t, matched), flush=True)
    print('overlap', shared())
