"""Check the two-port lemma on seven vertices. Python 3.12 standard library."""

from functools import cache
from itertools import combinations, permutations


def bits(mask):
    while mask:
        v = mask & -mask
        yield v
        mask -= v


def six():
    vertices = list(bits(63))
    edges = list(combinations(vertices, 2))
    ids = {a | b: 1 << j for j, (a, b) in enumerate(edges)}
    images = []
    for p in permutations(vertices):
        d = dict(zip(vertices, p))
        images.append([ids[d[a] | d[b]] for a, b in edges])
    done = set()
    for mask in range(1 << 15):
        if mask in done:
            continue
        ix = [k for k in range(15) if mask >> k & 1]
        done.update(sum(p[k] for k in ix) for p in images)
        g = dict.fromkeys(vertices, 0)
        for k in ix:
            a, b = edges[k]
            g[a] |= b
            g[b] |= a
        yield g
    assert len(done) == 32768


def perfect(g, mask):
    if not mask:
        return True
    x = mask & -mask
    return any(perfect(g, mask ^ x ^ y) for y in bits(g[x] & mask))


def play_from(g):
    @cache
    def play(mask):
        # Only distinguish 0, 1 and at least 2 terminal pegs.
        if mask.bit_count() <= 1:
            return mask.bit_count()
        active = False
        for b in bits(mask):
            source = g[b] & mask
            if not source:
                continue
            active = True
            for a in bits(source):
                for c in bits(g[b] & ~mask):
                    if play(mask ^ a ^ b ^ c) == 2:
                        return 2
        # A nonempty proper set in a connected graph has a move if not independent.
        return 1 if active else 2

    return play


def paths(g, end):
    start = 64
    if end == start:
        for y in bits(g[start]):
            yield start | y
        return

    def visit(v, used):
        if g[v] & end:
            yield used | end
            return  # No need to continue from this prefix.
        if used.bit_count() < 3:
            for y in bits(g[v] & ~used):
                yield from visit(y, used | y)

    yield from visit(start, start)


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask


def main():
    assert __debug__
    initial = boards = cases = longer = 0
    for g in six():
        initial += 1
        for links in range(64):
            h = {b: v | (64 if b & links else 0) for b, v in g.items()}
            h[64] = links
            if not all(perfect(h, 127 ^ v) for v in h):
                continue
            if all(m.bit_count() == 6 for m in h.values()):
                continue
            boards += 1
            play = play_from(h)
            for end in h:
                candidates = sorted(paths(h, end), key=int.bit_count)
                assert candidates
                u = next(s for s in candidates
                         if all(play(127 ^ x) == 2 for x in subsets(s)))
                assert u.bit_count() <= 4
                longer += int(u.bit_count() > candidates[0].bit_count())
                cases += 1
            play.cache_clear()
    print("six, inputs, boards, ports, detours", initial, initial * 64, boards, cases, longer)
    assert (initial, boards, cases, longer) == (156, 4109, 28763, 1)

    # The pentagon 6-1-4-0-5-6 with triangle 1-2-3-1.
    example = dict(zip(bits(127), [48, 92, 10, 6, 3, 65, 34]))
    f = play_from(example)
    assert f(127 ^ 82) == 1
    assert all(f(127 ^ x) == 2 for x in subsets(113))
    print("short path", f(127 ^ 82), "detour", min(f(127 ^ x) for x in subsets(113)))


if __name__ == "__main__":
    main()
