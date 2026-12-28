"""The two-target projection and one-hole moves on explicit larger-surplus boards."""
from functools import cache
from itertools import combinations


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def verify(q, r, k, extra):
    # Nonnegative entries attach to targets. A negative value -1-j
    # attaches to subdivision j instead, permitting Z-Z edges.
    m = q + r
    outer = len(extra)
    n = 2*m - 2 + 2*k + 3*outer
    adj = [0]*n

    def link(a, b):
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    cur = m
    for start, length in [(0, q), (q, r)]:
        for a in range(start, start+length-1):
            link(a, cur)
            link(a+1, cur)
            cur += 1
    targets = (1 << m)-1
    original = z = ((1 << cur)-1) ^ targets
    x = cur
    cur += 2*k
    for a, b in combinations(range(x, cur), 2):
        link(a, b)
    for a in range(x, cur):
        link(a, (a-x)//2 % q)
        link(a, q + (a-x)//2 % r)
    for j in extra:
        link(j if j >= 0 else m-1-j, cur)
        link(cur, cur+1)
        link(cur, cur+2)
        z |= 1 << cur
        targets |= 6 << cur
        cur += 3
    assert cur == n

    def hood(bit):
        return adj[bit.bit_length()-1]

    @cache
    def matching(mask):
        if not mask:
            return 0
        a = next(bits(mask))
        return max([matching(mask ^ a)] +
                   [1+matching(mask ^ a ^ b) for b in bits(mask & hood(a))])

    @cache
    def alpha(mask):
        if not mask:
            return 0
        a = next(bits(mask))
        return max(alpha(mask ^ a), 1+alpha((mask ^ a) & ~hood(a)))

    full = (1 << n)-1
    size = targets.bit_count()
    assert alpha(full) == size
    t = n - size - matching(full)
    assert t + 1 == k
    cover = matching(full ^ targets)
    assert cover >= k + int(min(extra) < 0)

    exposed = 1 | (1 << q)
    collected = 0
    part = z
    while part:
        neighbours = 0
        for a in bits(part):
            neighbours |= hood(a) & targets
        assert neighbours.bit_count() > part.bit_count()
        after = (neighbours & ~exposed).bit_count()
        assert after >= part.bit_count()
        if after == part.bit_count():
            collected |= part
        part = (part-1) & z
    assert collected == original

    @cache
    def play(mask):
        best = 0
        for middle in bits(mask):
            adjacent = hood(middle)
            for source in bits(mask & adjacent):
                for dest in bits(~mask & adjacent):
                    best = max(best, play(mask ^ middle ^ source ^ dest))
                    if best == size:
                        return best
        return best or mask.bit_count()

    scores = [play(full ^ (1 << h)) for h in (x, x+1)]
    assert 2*max(scores) >= size
    print(q, r, k, extra, n, size, t, cover, scores)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for case in [(1, 1, 4, (0,)), (2, 1, 4, (-1,)), (2, 2, 2, (1, 3)),
                 (3, 2, 2, (-1, -3)), (3, 3, 2, (2,)), (2, 2, 4, (1,))]:
        verify(*case)
