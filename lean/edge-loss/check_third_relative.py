"""Finite checks for ThirdRelative.md, Python 3.12+, no packages."""
from itertools import combinations, product
from math import comb


def fib(i):
    a, b = 0, 1
    for _ in range(i):
        a, b = b, a+b
    return a


def parity_and_averages():
    m = 4
    u, y = m, m+1
    R = frozenset(range(m))
    parts = [frozenset(k) for i in range(m+1) for k in combinations(R, i)]
    edges = list(combinations(R, 2))
    cases = branches = unions = 0
    for mask in range(1 << len(edges)):
        e = [edge for i, edge in enumerate(edges) if mask >> i & 1]
        ind = [s for s in parts if all(i not in s or j not in s for i, j in e)]
        w = max(map(len, ind))
        tops = [s for s in ind if len(s) == w]
        for C, B, k in product(parts, parts, (0, 1)):
            if len(C) < 2:
                continue
            a = min(len(C & s) for s in tops)
            chosen = next(s for s in tops if len(C & s) == a)
            wb = max(len(s) for s in ind if not s & B)
            ab = min(len(s & C) for s in ind if len(s) == wb and not s & B)
            # Enumerate allowed sets independently, testing new edges.
            groups = [[], []]
            for s, p, r in product(ind, (0, 1), (0, 1)):
                if p and C & s or r and B & s or k and p and r:
                    continue
                t = set(s)
                if p:
                    t.add(u)
                if r:
                    t.add(y)
                if not p:
                    groups[0].append(t)
                groups[1].append(t)
            for g, sets in enumerate(groups):
                cases += 1
                z = max(map(len, sets))
                bind = {u, y} if g else C | ({y} if k else set())
                best = min(len(t & bind) for t in sets if len(t) == z)
                opts = [t for t in sets if len(t) == z and len(t & bind) == best]
                if g:
                    assert (best > 0) == (z > w)
                    if z == w:
                        assert a > 0 and wb < w
                    if not B & chosen:
                        assert z > w
                else:
                    assert z == max(w, wb+1)
                    if any(y in t for t in opts):
                        branches += 1
                        assert best == ab+k and z == wb+1
                    else:
                        assert best == a and z == w and wb < w and B & chosen
                    if not B & chosen:
                        assert all(y in t for t in opts)
                        assert z == w+1 and best == a+k
    for m in range(2, 10):
        for j, z in product(range(m+1), range(-1, m+2)):
            B = set(range(j))
            count = sum(len(B.union(t)) <= z for r in range(m+1)
                        for t in combinations(range(m), r))
            assert count == 2**j * sum(comb(m-j, i) for i in range(z-j+1))
            unions += 1
    print("far ends", cases, "minimizers with y at ordinary entrance", branches)
    print("union counts", unions)


def odd_entrance_sum():
    count = 0
    for m in range(4, 40):
        for c in range(2, m-1):
            for w in range(1, m-c):
                # Multiply the two expressions by 2^binom(w+1, 2).
                terms = sum(comb(m, c+a)*comb(c+a, a)*comb(m-c-a, w+1-a)
                            for a in range(1, w+2))
                assert terms == (2**(w+1)-1)*comb(m, w+1)*comb(m-w-1, c)
                rhs = (2**(w+1)-1)*(m-w-c)*comb(m, w)*comb(m-w, c)
                assert (w+1)*terms == rhs
                count += 1
    print("odd entrance identities", count)


def avoidance_moments():
    count = 0
    for m in range(2, 13):
        for w in range(1, m):
            total = first = second = 0
            for c in range(m+1):
                for t in combinations(range(m), c):
                    value = comb(m-len(t), w)
                    total += 1
                    first += value
                    second += value*value
            # J is the intersection with {0,...,w-1} of a random w-set.
            moment = sum(1 << sum(i < w for i in t)
                         for t in combinations(range(m), w))
            assert total == 1 << m
            assert first*(1 << w) == comb(m, w)*total
            assert second*(1 << (2*w)) == comb(m, w)*moment*total
            count += 1
    print("avoidance moments", count)


def replay(q, g, k, ty, tu, e):
    # A dense R with a planted independent triple. Two new vertices
    # may be saved or used. No random hypotheses are used in the replay.
    length = q-2-g
    odd = length & 1
    size = fib(q)//3
    nsave = tu+ty if g else 0
    y, u = -1, -2
    a, b, center, c, f = -3, -4, -5, -6, -7
    path = [-8-i for i in range(length)]
    if not g:
        u = path[-1]
    I = {0, 1, 2}
    if g:
        ci = set() if tu else {0, 1}
        bi = set() if ty else {1, 2}
        h = 3
        near_i = ci | bi
        m = fib(q)-1-2*odd+3*nsave+len(I)+len(near_i)-size+e
    else:
        ci = {0} if odd and not (ty and k) else set()
        bi = set() if ty else {1, 2}
        h = 0
        near_i = ci
        m = fib(q)+3-odd+len(I)+len(ci)-(1-ty)*(1+k)-size+e
    R = set(range(m))
    C = ci | set(range(3, 3+size-h-len(ci)))
    if g:
        B = bi | set(range(m-(h-len(bi-ci)), m))
    else:
        B = bi | {m-3, m-2, m-1}
    assert B <= R and C <= R
    K = C | B if g else C
    assert len(K) == size and K & I == near_i
    assert len(C) >= 2 and len(B-C) >= 1
    target = I | ({u} if g and tu else set()) | ({y} if ty else set())
    far = R | {y} | ({u} if g else set())
    vertices = far | {a, b, center, c, f} | set(path)
    graph = {i: set() for i in vertices}

    def edge(v, w):
        assert v != w
        graph[v].add(w)
        graph[w].add(v)

    for v, w in combinations(sorted(R), 2):
        if not {v, w} <= I:
            edge(v, w)
    for v in C:
        edge(v, u)
    for v in B:
        edge(v, y)
    if k:
        edge(y, u)
    if g:
        edge(path[-1], y)
        edge(path[-1], u)
    for walk in ([b, a, center, c, f], [center]+path):
        for v, w in zip(walk, walk[1:]):
            edge(v, w)

    def independent(t):
        return not any(graph[z] & t for z in t)

    assert independent(target)
    portals = {u, y} if g else C | ({y} if k else set())
    # Every independent set in R lies in I or is a singleton.
    cores = [set(t) for r in range(4) for t in combinations(I, r)]
    cores += [{v} for v in R-I]
    outer = [set(t) for r in range(len(far-R)+1) for t in combinations(far-R, r)]
    possible = [s | t for s in cores for t in outer if independent(s | t)]
    assert len(target) == max(map(len, possible))
    assert odd == int(all(s & portals for s in possible if len(s) == len(target)))

    # Check the pagoda difference directly against the initial
    # five-site loss and the required terminal occupation.
    weights = [fib(length+4+g-i) for i in range(1, length+1)]
    weight = {v: (1+int(v in K)) for v in R}
    if g:
        weight[y] = weight[u] = 3
    else:
        weight[y] = 1+k
    for i, v in enumerate(path):
        weight[v] = weights[i]
    for v in weight:
        for w in graph[v] & weight.keys():
            for z in (graph[w] & weight.keys())-{v}:
                assert weight[v]+weight[w] >= weight[z]
    terminal = target | {path[i] for i in range(1, length, 2)}
    assert (sum(weight.values())-sum(weight[v] for v in terminal)
            - weights[0]-2*weights[1]) == e
    terminal |= {center, b, f}
    assert independent(terminal)

    pegs = vertices - {a}
    jumps = []
    jobs = [0, 0]
    lower = [0, 0]
    spare = e
    stock = R-K-I
    fixed = None
    if not g and not ty and not k:
        fixed = max(B & stock)
        stock.remove(fixed)

    def jump(v, w, z):
        assert len({v, w, z}) == 3 and v in graph[w] and z in graph[w]
        assert v in pegs and w in pegs and z not in pegs
        pegs.difference_update((v, w))
        pegs.add(z)
        jumps.append((v, w, z))

    def drain(hole):
        nonlocal spare
        while spare:
            v, w = stock.pop(), stock.pop()
            jump(v, w, hole)
            stock.add(hole)
            hole = w
            spare -= 1

    def refill(z):
        nonlocal fixed
        if fixed is not None:
            # Assigned to the first repeated near point, never to a final fill.
            assert z in C
            jump(y, fixed, z)
            hole, fixed = fixed, None
        else:
            v, hole = stock.pop(), stock.pop()
            jump(v, hole, z)
        drain(hole)

    first = sorted(C)
    if not g and k and not ty:
        first.insert(0, y)
    reuse = sorted(C)[:2]
    load = [0, 0]

    def near(kind):
        lower[kind] += 1
        if first:
            return first.pop(0)
        i = int(load[0] > load[1])
        z = reuse[i]
        load[i] += 1 + int(kind == 0)
        refill(z)
        return z

    def pair(z, land):
        # z is an occupied near point used to fill a port.
        v = max(stock & B) if z == y else stock.pop()
        stock.discard(v)
        jump(v, z, land)
        drain(v)

    shallow = sorted(B-C)
    owed = h+1-ty

    def open_port(z):
        if z in pegs:
            return
        if z == y:
            lower[0] += 1
            v = shallow.pop()
        else:
            v = near(0)
        pair(v, z)

    def fill(i):
        nonlocal owed
        if path[i] in pegs:
            return
        if i == length-1:
            jobs[0] += 1
            if g:
                open_port(u)
                jump(near(1), u, path[i])
            else:
                pair(near(0), path[i])
            return
        fill(i+1)
        if i == length-2:
            jobs[1] += 1
            if g:
                z = y if owed else u
                owed -= int(z == y)
                open_port(z)
            else:
                z = near(1)
            jump(z, path[i+1], path[i])
            return
        fill(i+2)
        jump(path[i+2], path[i+1], path[i])

    jump(c, center, a)
    jump(path[1], path[0], center)
    jump(a, center, path[0])
    fill(1)
    jump(path[1], path[0], center)
    for i in range(1, length, 2):
        fill(i)
    if g:
        assert not owed
        if ty:
            open_port(y)
        if tu:
            open_port(u)
        assert not shallow
    X, Y = jobs
    assert 2*X+Y == fib(q-g-1)+2-odd
    assert 3*X+2*Y == fib(q-g)+3-odd
    assert lower == ([X+Y-2+nsave, X] if g else jobs)
    assert not first and fixed is None and not spare
    for z in sorted(K & I):
        refill(z)
    assert not stock and pegs == terminal
    return len(jumps)


def main():
    parity_and_averages()
    odd_entrance_sum()
    avoidance_moments()
    count = [0, 0]
    moves = [0, 0]
    for q in (10, 11, 12):
        for g, k, ty, tu in product(range(2), repeat=4):
            if g:
                if tu and ty and k:
                    continue
                if bool(tu+ty) != bool((q-1) % 2):
                    continue
            else:
                if tu or k and ty and not (q % 2):
                    continue
            for e in (0, 1, 2):
                moves[g] += replay(q, g, k, ty, tu, e)
                count[g] += 1
    print("ordinary entrance, replay cases and jumps", count[0], moves[0])
    print("two ports, replay cases and jumps", count[1], moves[1])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
