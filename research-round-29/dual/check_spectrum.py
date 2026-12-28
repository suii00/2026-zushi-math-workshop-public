"""Direct plays for a prefix of triangles and a path, ending in square arms."""
from collections import deque
from itertools import permutations, product


def weight(d):
    # min(1, phi^(1-d)), as an integer pair a + b phi.
    a, b = 1, 0
    for _ in range(1, d):
        a, b = b-a, a
    return a, b


def nonnegative(a, b):
    u = 2*a+b  # twice a+b*phi equals u + b*sqrt(5)
    if b >= 0:
        return u >= 0 or 5*b*b >= u*u
    return u > 0 and u*u >= 5*b*b


def distances(adj, start):
    dist, parent = {start: 0}, {}
    line = deque([start])
    while line:
        i = line.popleft()
        for a in sorted(adj[i]):
            if a not in dist:
                dist[a], parent[a] = dist[i]+1, i
                line.append(a)
    return dist, parent


def test(a, b, t, copies):
    adj = []

    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)

    def add(prev=None):
        n = len(adj)
        adj.append(set())
        if prev is not None:
            join(prev, n)
        return n

    end = None
    target = set()
    for _ in range(b):
        middle = add(end)
        target.add(add(middle))
        entry = add(middle)
        end = add(entry)
        last = add(entry)
        join(last, end)
        target.add(last)
    for _ in range(a):
        new = add(end)
        target.add(new)
        end = add(new)

    pref = len(adj)
    line = []
    for _ in range(2*t+1):
        end = add(end)
        line.append(end)
    centre = end
    root = 1 if b else 0
    arms = []
    for _ in range(copies):
        u = add(centre)
        y = add(u)
        c = add(y)
        d = add(y)
        e = add(c)
        join(d, e)
        arms.append((u, y, c, d, e))

    dist, parent = distances(adj, root)
    assert dist[line[0]] == 2*a + 3*b + int(b > 0)
    rev, _ = distances(adj, centre)
    n = len(adj)
    assert n == 2*a+5*b+2*t+1+5*copies
    occ = set(range(n))
    paid = 0

    def jump(i, j, k):
        nonlocal paid
        assert j in adj[i] and k in adj[j] and k not in occ
        occ.remove(i)
        occ.remove(j)
        occ.add(k)
        paid += 1

    def operate(i, fill):
        nonlocal paid
        assert (i in occ) != fill
        if i == root:
            if fill:
                occ.add(root)  # C
            else:
                occ.remove(root)  # D
                paid += 1
        elif parent[i] == root:
            occ.remove(root)
            if fill:
                occ.add(i)  # L
            else:
                occ.remove(i)  # U
            paid += 1
            operate(root, True)
        else:
            j, k = parent[i], parent[parent[i]]
            if fill:
                jump(k, j, i)
                operate(k, True)
            else:
                operate(k, False)
                jump(i, j, k)
            operate(j, True)

    operate(line[0], False)
    for i in sorted(range(pref), key=dist.get, reverse=True):
        if i not in target:
            operate(i, False)
    for k in range(2, len(line), 2):
        jump(line[k], line[k-1], line[k-2])

    for h in range(0, copies, 2):
        u, y, c, d, e = arms[h]
        v, z, i, j, k = arms[h+1]
        jump(y, u, centre)
        jump(v, centre, u)
        jump(e, c, y)
        jump(d, y, c)
        jump(i, z, v)
        jump(j, k, i)
    assert all(not (adj[v] & occ) for v in occ)
    assert len(occ) == a+2*b+t+2*copies

    # For every oriented triple check the two weights at opposite ends.
    f = [weight(dist[i]) for i in range(n)]
    g = [weight(rev[i]) if i <= centre else (0, 0) for i in range(n)]
    checks = 0
    for j in range(n):
        for i, k in permutations(adj[j], 2):
            checks += 1
            projected = 0  # C+L-U across the centre
            if j == centre:
                projected = int(k > centre)
            elif j > centre:
                projected = int(i == centre) - int(k == centre)
            for values, count in ((f, 0), (g, projected)):
                assert nonnegative(values[i][0]+values[j][0]-values[k][0]-count,
                                   values[i][1]+values[j][1]-values[k][1])
    return paid, checks


def cones():
    total = 0
    for x, y, e in product(range(10), repeat=3):
        for s in range(3*e+2):
            direct = s <= min(2*e+x, 2*e+y, 3*e)
            # Include half-integral multiplicities of the two-point piece.
            allowed = [j for j in range(s//3+1)
                       if j <= x and j <= y and s-3*j <= 2*(e-j)]
            assert bool(allowed) == direct
            if allowed:
                assert min(allowed) == max(0, s-2*e)
            total += 1
    return total


def main():
    print('cone', cones())
    data = [test(a, b, t, k) for a, b, t, k in product(
        range(4), range(4), range(1, 5), [2, 4, 8])]
    print('plays', len(data), 'max paid', max(a for a, _ in data),
          'oriented triples', sum(b for _, b in data))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    main()
