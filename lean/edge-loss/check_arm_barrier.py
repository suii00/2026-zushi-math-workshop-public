"""Check the seven-vertex potential and replay the four constructive families."""

from itertools import permutations

EDGES = [(1, 2), (2, 3), (3, 4), (4, 5), (3, 6), (6, 7)]
TARGET = {1, 3, 5, 7}


def table(special):
    """Rebuild scores from upper bounds. Bit i-1 corresponds to vertex i."""
    n = 128
    masks = [2**(i-1) + 2**(j-1) for i, j in EDGES]
    jumps = []
    for a, b, c in permutations(range(7), 3):
        if 2**a + 2**b in masks and 2**b + 2**c in masks:
            jumps.append((2**a + 2**b, 2**a + 2**b + 2**c))
    inside = [[s ^ m for take, m in jumps if s & m == take] for s in range(n)]
    opening = {127 - 2**a for a in range(7)} if special else set()
    for _ in range(7):
        opening |= {t for s in opening for t in inside[s]}
    dist = [10**6]*n
    dist[127] = 0
    edges = []
    for s in range(n):
        for t in inside[s]:
            assert s not in opening or t in opening
            edges.append((s, t, 0))
        edges.append((s, s ^ 1, -1 if s & 1 else 3))
        if s & 1:
            edges.append((s, s ^ 3, -2 if s & 2 else 2))
        if s in opening:
            if not s & 1:
                dist[s ^ 1] = min(dist[s ^ 1], 1)
            elif not s & 2:
                dist[s ^ 3] = min(dist[s ^ 3], 0)
    for _ in range(n-1):
        for s, t, cost in edges:
            dist[t] = min(dist[t], dist[s] + cost)
    assert max(dist) < 1000 and dist[127] == 0 and dist[126] == -1
    assert all(dist[t] <= dist[s] + cost for s, t, cost in edges)
    assert all(dist[s ^ 1] <= 1 for s in opening if not s & 1)
    assert all(dist[s ^ 3] <= 0 for s in opening if s % 4 == 1)
    selected = sum(2**(i-1) for i in TARGET)
    bounds = [1000, 1000]
    for s in range(n):
        if any(s & m == m for m in masks):
            continue
        loss = 4 - bin(s).count("1")
        assert loss > 0 or s == selected
        changed = int(bool(s & ~selected))
        bounds[changed] = min(bounds[changed], dist[s] + 4*loss)
    assert bounds == ([4, 3] if special else [6, 3])
    return sorted(opening), dist


def replay(k, t):
    """Build the tree and check every jump, the prefix, target and price."""
    assert k >= 3 and t >= 11 and t % 2 == 1
    r = (6*k-2)//7
    h = 6*k-7*r-1
    g, residue = divmod(k, 3)
    critical = residue == 0 and h == 1
    if residue == 0 and not critical:
        row = 1
        u, q, w = r-2*g+1, 3*g-1-r, 2*(r-2*g+1)-1
    elif residue == 1:
        row = 2
        u, q, w = r-2*g-1, 3*g-r, 2*(r-2*g-1)+1
    elif residue == 2:
        row = 3
        u, q, w = r-2*g-1, 3*g+1-r, 2*(r-2*g-1)
    else:
        row = 4
        u, q, w = r-2*g-1, 3*g-r, 2*(r-2*g-1)+2
    assert min(u, q, w) >= 0 and (row != 1 or u > 0)
    assert w == (6*r - 4*k + int(h >= 2) + 2)//3

    # The hub is vertex 0, the path is 1,...,t and the two exterior
    # vertices are t+1,t+2. A branch is identified by its offset.
    bases = [t+2+7*i for i in range(r)]
    vertices = set(range(t+1))
    target = set(range(1, t+1, 2))
    edges = {(a, a+1) for a in range(t+2)}
    for i in bases:
        vertices.update(range(i+1, i+8))
        target.update(i+a for a in TARGET)
        edges.add((0, i+1))
        edges.update((i+a, i+b) for a, b in EDGES)
    edges |= {(b, a) for a, b in edges}
    hole = 0 if row == 1 else bases[0]+7
    occupied = vertices - {hole}
    outside = []

    def jump(a, b, c):
        assert a != c and (a, b) in edges and (b, c) in edges
        if {a, b, c} - vertices:
            outside.append({(t+2, t+1, t): 'F', (t+1, t, t-1): 'S',
                            (t, t+1, t+2): 'E'}[a, b, c])
        assert {a, b} & vertices <= occupied and c not in occupied
        occupied.difference_update([a, b])
        if c in vertices:
            occupied.add(c)

    def local(i, *moves):
        for a, b, c in moves:
            jump(i+a, i+b, i+c)

    def pair(i):
        local(i, (4, 3, 2), (7, 6, 3))

    arms = iter(bases)

    def extra_b():
        i = next(arms)
        jump(i+2, i+1, 0)
        pair(i)
        local(i, (3, 2, 1))

    def feed(i):
        nonlocal q, w
        while q:
            j = next(arms)
            jump(j+1, 0, i+1)
            local(j, (3, 2, 1), (7, 6, 3), (4, 3, 2), (1, 2, 3))
            extra_b()
            i = j
            q -= 1
        if w:
            j = next(arms)
            jump(j+1, 0, i+1)
            local(j, (3, 2, 1), (7, 6, 3), (4, 3, 6))
            w -= 1
        else:
            jump(1, 0, i+1)

    expected = w
    if row != 1:
        i = next(arms)
        local(i, (3, 6, 7), (1, 2, 3))
        if row == 3:
            local(i, (4, 3, 6), (7, 6, 3))
        else:
            local(i, (4, 3, 2))
            feed(i)
            local(i, (1, 2, 3))
            if critical:
                jump(2, 1, 0)
            else:
                extra_b()
        feed(i)
    for _ in range(u):
        i = next(arms)
        jump(i+2, i+1, 0)
        pair(i)
        feed(i)
        jump(i+2, i+1, 0)
        feed(i)
    assert not w and not q and next(arms, None) is None and 0 not in occupied

    def fill(i):
        if i in occupied:
            return
        if i < t:
            fill(i+1)
        if i < t-1:
            fill(i+2)
        jump(i+2, i+1, i)

    for i in range(1, t+1, 2):
        fill(i)
    if not critical:
        jump(t, t+1, t+2)
        jump(t+2, t+1, t)
    assert ''.join(outside[:2]) in {'FS', 'SF', 'FF', 'FE'}
    assert all(a not in occupied or b not in occupied for a, b in edges)
    changed = occupied - target
    assert len(changed) == len({(a-t-3)//7 for a in changed if a > t}) == expected
    assert len(target)-len(occupied) == k-1

    # a*phi+b = phi^(t-h) exactly
    a, b = 0, 1
    for _ in range(t-h):
        a, b = a+b, a
    price = outside.count('F')+outside.count('E')-1, outside.count('S')
    if critical:
        assert price == (a, b)
    else:
        assert price == (2, 0) and a >= 2
    return row


def main():
    if not __debug__:
        raise SystemExit('Run without Python -O')
    for special in (False, True):
        opening, costs = table(special)
        print('special', special, 'opening', len(opening), 'scores', len(costs))
    counts = [0]*4
    for k in range(3, 88):
        for t in (11, 13, 15):
            counts[replay(k, t)-1] += 1
    print('successful replays by row', counts)


if __name__ == '__main__':
    main()
