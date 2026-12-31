"""Replay three lower-bound strategies on a black graph and its white holes."""

from collections import Counter, deque
from functools import cache
from itertools import combinations
from random import Random

STAT = Counter()


def vertices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def components(row, mask):
    while mask:
        area = queue = mask & -mask
        while queue:
            x = queue & -queue
            queue -= x
            new = row[x.bit_length() - 1] & mask & ~area
            queue |= new
            area |= new
        yield area
        mask -= area


@cache
def decomposition(black):
    n = len(black)
    full = (1 << n) - 1
    best = (-1, -1)
    for removed in range(1 << n):
        parts = tuple(components(black, full ^ removed))
        size = removed.bit_count()
        key = sum(q.bit_count() % 2 for q in parts) - size, size
        if key > best:
            best, barrier, groups = key, removed, parts
    assert all(q.bit_count() % 2 for q in groups)

    @cache
    def matching(p):
        if not p:
            return ()
        x = next(vertices(p))
        rest = p ^ (1 << x)
        ans = matching(rest)
        for y in vertices(black[x] & rest):
            other = ((x, y),) + matching(rest ^ (1 << y))
            if len(other) > len(ans):
                ans = other
        return ans

    u = len(matching(full))
    assert best[0] == n - 2 * u
    for q in groups:
        for x in vertices(q):
            assert 2 * len(matching(q ^ (1 << x))) == q.bit_count() - 1

    def assign(a, available):
        if not a:
            return (), available
        x = next(vertices(a))
        for q in available:
            if not black[x] & q:
                continue
            suffix = assign(a ^ (1 << x), tuple(r for r in available if r != q))
            if suffix is not None:
                p = next(vertices(black[x] & q))
                pairs, unused = suffix
                return ((x, p, q),) + pairs, unused
        return None

    assigned, free = assign(barrier, groups)
    assert len(free) == n - 2 * u
    permanent = []
    for x, p, q in assigned:
        permanent.append((x, p))
        permanent.extend(matching(q ^ (1 << p)))
    own = {q: matching(q ^ (q & -q)) for q in free}
    return u, assigned, free, tuple(permanent), own


def path_edges(start, end, out):
    before = {start: None}
    queue = deque([start])
    while queue:
        v = queue.popleft()
        for edge in out[v]:
            j = edge[2]
            if j not in before:
                before[j] = edge
                queue.append(j)
    path = []
    while end != start:
        e = before[end]
        path.append(e)
        end = e[0]
    return path[::-1]


def mark_or_cycle(groups, white):
    # Edges are (first triangle, first port, second triangle, second port, white).
    adj = {q: [] for q in groups}
    tree = {q: [] for q in groups}
    for w, hood in enumerate(white):
        contacts = []
        for q in groups:
            assert (hood & q).bit_count() <= 1
            if hood & q:
                contacts.append((q, next(vertices(hood & q))))
        for (i, a), (j, b) in combinations(contacts, 2):
            adj[i].append((i, a, j, b, w))
            adj[j].append((j, b, i, a, w))
    marked = {}
    for q in groups:
        if q in marked:
            continue
        marked[q] = next(vertices(q))
        queue = deque([q])
        while queue:
            i = queue.popleft()
            for _, a, j, b, w in adj[i]:
                if j in marked:
                    continue
                marked[j] = b
                tree[i].append((i, a, j, b, w))
                tree[j].append((j, b, i, a, w))
                queue.append(j)
    for i in groups:
        for e in adj[i]:
            _, a, j, b, _ = e
            if a == marked[i] or b == marked[j]:
                continue
            cycle = [e] + path_edges(j, i, tree)
            for k, edge in enumerate(cycle):
                if cycle[k - 1][3] != edge[1]:
                    return None, cycle[k:] + cycle[:k]
            raise AssertionError("uncovered edge without a turn")
    candidates = sum(q ^ (1 << y) for q, y in marked.items())
    assert all((hood & candidates).bit_count() <= 1 for hood in white)
    return marked, None


def play(black, white):
    n = len(black)
    full = (1 << n) - 1
    assert n == len(white) and all((white[x] >> x) & 1 for x in range(n))
    row = list(black) + list(white)
    for w, hood in enumerate(white):
        for x in vertices(hood):
            row[x] |= 1 << (n + w)
    u, assigned, free, permanent, own = decomposition(black)

    def jump(x, y, z):
        nonlocal state
        assert len({x, y, z}) == 3
        assert state >> x & 1 and state >> y & 1 and not (state >> z & 1)
        assert row[x] >> y & 1 and row[y] >> z & 1
        state ^= (1 << x) | (1 << y) | (1 << z)
        STAT["moves"] += 1

    def conflict(mask):
        for i in vertices(mask):
            for j in vertices(row[i] & mask):
                return i, j
        return None

    def settle(q):
        assert state & q and q & ~state
        while conflict(q & state):
            for y in vertices(q & state):
                if row[y] & q & state and row[y] & q & ~state:
                    jump(next(vertices(row[y] & q & state)), y, next(vertices(row[y] & q & ~state)))
                    break
            else:
                raise AssertionError("missing internal jump")
        assert state & q

    def three(x, p, q):
        y, z = next((y, z) for y in vertices(black[p] & q & ~(1 << x))
                    for z in vertices(black[y] & q & ~((1 << x) | (1 << p))))
        jump(x, p, n + p)
        jump(z, y, p)
        jump(n + p, p, y)
        settle(q)
        STAT["paths"] += 1

    state = full
    pending = []
    for x, p, q in assigned:
        if q.bit_count() == 1:
            pending.append((x, p))
        else:
            three(x, p, q)
    bonus = len(assigned) - len(pending)
    triangles = []
    for q in free:
        if q.bit_count() >= 5:
            x, p = next((x, p) for x in vertices(q) for p in vertices(q & black[x])
                        if any(black[y] & q & ~((1 << x) | (1 << p))
                               for y in vertices(black[p] & q & ~(1 << x))))
            three(x, p, q)
        elif q.bit_count() == 3:
            for w, hood in enumerate(white):
                if (hood & q).bit_count() >= 2:
                    a, b, *_ = vertices(hood & q)
                    x = next(vertices(q ^ (1 << a) ^ (1 << b)))
                    jump(x, a, n + w)
                    jump(b, n + w, a)
                    STAT["local"] += 1
                    break
            else:
                triangles.append(q)
    while True:
        mark, cycle = mark_or_cycle(triangles, white)
        if cycle is None:
            break
        for k in reversed(range(len(cycle))):
            q, a, _, b, w = cycle[k]
            other = cycle[k - 1][3]
            z = next(vertices(q & ~((1 << other) | (1 << a))))
            jump(z, a, n + w)
            jump(b, n + w, a)
            triangles.remove(q)
        STAT["cycle"] += 1
    assert state & ~full == 0
    t = len(triangles)
    target = state ^ sum((1 << x) | (1 << y) for x, y in pending) ^ sum(triangles)
    for x, p in pending:
        target |= 1 << p
        jump(x, p, n + p)
    for q in triangles:
        r, x, y = vertices(q)
        target |= 1 << r
        jump(x, y, n + y)
    assert conflict(target) is None
    while (c := conflict(state)) is not None:
        v, w = c
        assert v < n <= w
        if target >> (w - n) & 1:
            jump(v, w, w - n)
        else:
            jump(w, v, n + v)
    black_count = state.bit_count()
    assert black_count >= len(free) - t + bonus

    # Simulate the common prefix first, without choosing the survivors.
    pairs = list(permanent)
    exposed = 0
    for q in free:
        if q not in mark:
            exposed |= q & -q
            pairs.extend(own[q])
    whites = sum(1 << y for _, y in pairs) | sum(1 << y for y in mark.values())
    assert whites.bit_count() == u and not (whites & exposed)
    transfers = []
    while True:
        transfer = next(((w, next(vertices(white[w] & exposed))) for w in vertices(whites)
                         if white[w] & exposed), None)
        if transfer is None:
            break
        w, z = transfer
        transfers.append((w, z))
        whites ^= (1 << w) | (1 << z)
        exposed ^= 1 << z
    keep = []
    debt = 0
    for q, y in mark.items():
        r, x = sorted(vertices(q ^ (1 << y)),
                      key=lambda v: (row[v] & (whites << n)).bit_count())
        pairs.append((x, y))
        keep.append(r)
        debt += (row[r] & (whites << n)).bit_count()
    assert 2 * debt <= u
    state = full
    for x, y in pairs:
        jump(x, y, n + y)
    for w, z in transfers:
        jump(n + w, z, n + z)
    assert state == (whites << n) | exposed | sum(1 << v for v in keep)
    middle = state
    for r in keep:
        while row[r] & state:
            w = next(vertices(row[r] & state))
            jump(w, r, n + r)
            STAT["hit"] += 1
            if row[n + r] & state:
                z = next(vertices(row[n + r] & state))
                assert z not in keep
                jump(z, n + r, r)
                STAT["return"] += 1
            else:
                break
    assert conflict(state) is None
    white_count = state.bit_count()
    assert white_count >= t + u - debt
    state = middle
    while (c := conflict(state)) is not None:
        v, w = c
        jump(w, v, n + v)
    matching_count = state.bit_count()
    assert matching_count >= u
    best = max(black_count, white_count, matching_count)
    assert 7 * best >= 2 * (n + bonus)
    STAT["boards"] += 1


def graph(n, edges):
    row = [0] * n
    for x, y in edges:
        assert x != y
        row[x] |= 1 << y
        row[y] |= 1 << x
    return tuple(row)


def exhaustive(n):
    choices = [(i, j) for i in range(n) for j in range(n) if i != j]
    conflicts = list(combinations(range(n), 2))
    for bm in range(1 << len(conflicts)):
        black = graph(n, (conflicts[i] for i in vertices(bm)))
        for mask in range(1 << len(choices)):
            white = [1 << j for j in range(n)]
            for k in vertices(mask):
                w, x = choices[k]
                white[w] |= 1 << x
            play(black, white)


def examples():
    # Three triangles. The unmarked contacts give a cycle, including
    # cases where two distinct pairs of contacts join the same triangles.
    triangles = graph(9, (edge for start in (0, 3, 6)
                          for edge in combinations(range(start, start + 3), 2)))
    for edges in (((0, 3), (4, 6), (7, 1)), ((0, 3), (1, 4))):
        w = [1 << j for j in range(9)]
        for i, v in edges:
            w[i] |= 1 << v
        play(triangles, w)
    # The two outside white tokens attack different unmarked vertices.
    b = graph(8, [(0, 1), (0, 2), (1, 2), (3, 4), (5, 6)])
    w = [1 << j for j in range(8)]
    w[4] |= 1 << 1
    w[6] |= 1 << 2
    w[1] |= 1 << 7
    play(b, w)
    rng = Random(32719)
    for n in range(5, 11):
        for i in range(150):
            density = rng.randrange(1, 9)
            b = graph(n, (e for e in combinations(range(n), 2) if rng.randrange(10) < density))
            w = [rng.randrange(1 << n) | (1 << j) for j in range(n)]
            play(b, w)
    for i in range(500):
        w = [1 << j for j in range(9)]
        for j in range(9):
            for start in (0, 3, 6):
                if j // 3 != start // 3 and rng.randrange(5) == 0:
                    w[j] |= 1 << (start + rng.randrange(3))
        play(triangles, w)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in range(1, 5):
        STAT.clear()
        exhaustive(n)
        print("all", n, STAT["boards"], STAT["moves"])
    STAT.clear()
    examples()
    keys = ("boards", "moves", "paths", "local", "cycle", "hit", "return")
    assert all(STAT[k] for k in keys)
    print("sample", *(STAT[k] for k in keys))


if __name__ == "__main__":
    main()
