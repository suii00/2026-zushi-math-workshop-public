"""Independent projections and examples for CommonCentre.md."""
from functools import cache
from itertools import combinations


WORDS = set(' S U SR UR SD UD URU SS URUR SRU SU US SUR URD URR URS'.split(' '))


def project(k):
    # Edges of the actual little board used for projections. Vertex 0
    # is the centre, 1 is the spare, i and i+k are root and child.
    adj = [set() for _ in range(2*k+2)]

    def edge(a, b):
        adj[a].add(b)
        adj[b].add(a)

    edge(0, 1)
    arms = range(2, k+2)
    for i in arms:
        edge(0, i)
        edge(i, i+k)
        edge(i, i ^ 1)
    moves = set()
    for b, around in enumerate(adj):
        for a in around:
            for c in around - {a}:
                path = {a, b, c}
                letters = []
                for i in arms:
                    if i+k in path:
                        assert i in path
                        letters.append('D' if c == i+k else 'U')
                    elif i in path:
                        letters.append('R' if c == i else 'S')
                    else:
                        letters.append('')
                effects = tuple(0 if v not in path else 1 if c == v else -1
                                for v in (0, 1))
                moves.add((effects, tuple(letters)))
    return moves


def opening(active):
    # The other letters are determined by the change of occupation at
    # 0 and 1. Use the opposite viewpoint on the two reversed cuts.
    flip = str.maketrans('SURD', 'DRUS')
    steps = set()
    for (h, s), (a, b) in project(2):
        top = 'S' if s > 0 else 'R' if s < 0 else 'U' if h > 0 else 'D' if h < 0 else ''
        if active:
            top, a = top.translate(flip), a.translate(flip)
        steps.add((top, a, b))
    queue = [('', '', '')]
    seen = set(queue)
    for item in queue:
        for step in steps:
            target = tuple(x+y for x, y in zip(item, step))
            if all(w in WORDS for w in target) and target not in seen:
                seen.add(target)
                queue.append(target)
    return len(steps), len(seen)


def close(k):
    steps = project(k)
    # (occupancy of centre, departures and returns at spare, arm words)
    queue = [(0, 0, ('',)*k)]
    seen = set(queue)
    records = set()
    for h, s, arm in queue:
        if h == 0 and s != 1:
            records.add(arm)
        for (dh, ds), step in steps:
            if not 0 <= h+dh <= 1:
                continue
            if ds == 1 and s != 1 or ds == -1 and s != 0:
                continue
            words = tuple(x+y for x, y in zip(arm, step))
            entry = (h+dh, s+abs(ds), words)
            if all(w in WORDS for w in words) and entry not in seen:
                seen.add(entry)
                queue.append(entry)
    return len(seen), len(records)


def bits(m):
    while m:
        i = m & -m
        yield i
        m -= i


def graph(t, weak, external):
    # h and its optional mate, then t blocks x_i,y_i,a_i,b_i.
    # x_i in the first 'weak' blocks have no possible proximal mark.
    size = 4*t+1+external
    adj = {1 << i: 0 for i in range(size)}
    offset = 1+external

    def edge(i, j):
        adj[1 << i] |= 1 << j
        adj[1 << j] |= 1 << i

    def clique(nodes):
        for i, j in combinations(nodes, 2):
            edge(i, j)

    near = range(offset, size, 4)
    clique([*range(offset), *near[:weak]])
    d = 0
    for i, x in enumerate(near):
        edge(0, x)
        edge(x, x+1)
        clique(range(x+(i < weak), x+4))
        d += 3 << x
    full = (1 << size)-1

    @cache
    def alpha(m):
        if not m:
            return 0
        i = m & -m
        return max(alpha(m-i), 1+alpha((m-i) & ~adj[i]))

    h = full-d
    assert alpha(full) == alpha(h) == t+1
    matching = [(x, x+1) for x in near]+[(x+2, x+3) for x in near]
    if external:
        matching.append((0, 1))
    assert all(adj[1 << i] & (1 << j) for i, j in matching)
    assert sum((1 << i)+(1 << j) for i, j in matching) == full-(1-external)
    assert size-alpha(full)-len(matching) == t
    assert h.bit_count()-alpha(h) == len(matching)-t
    for x in near[:weak]:
        assert not adj[1 << x] & (h & ~((1 << offset)-1))

    # Search from one hole. Stop as soon as the target alpha is reached.
    jumps = {(a+b, c) for a in adj for b in bits(adj[a])
             for c in bits(adj[b]-a)}

    @cache
    def reaches(m):
        if m.bit_count() == t+1:
            return not any(adj[i] & m for i in bits(m))
        for p, c in sorted_jumps:
            if m & (p+c) == p and reaches(m-p+c):
                return True
        return False

    sorted_jumps = sorted(jumps)
    assert any(reaches(full-i) for i in adj)
    return size, t+1, len(matching), t+1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for active in (False, True):
        counts = opening(active)
        print('opening', active, counts, flush=True)
        assert counts == (15, 291)
    for k in (2, 4):
        counts = close(k)
        print('close', k, counts, flush=True)
        assert counts == ((197, 58) if k == 2 else (82905, 27139))
    for args in ((3, 2, 0), (4, 4, 1), (5, 3, 0), (6, 6, 1)):
        print(args, graph(*args), flush=True)
