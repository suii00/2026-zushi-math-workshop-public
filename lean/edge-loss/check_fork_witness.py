"""Direct checks of the four projections in ForkWitness.md."""

from collections import Counter, deque
from itertools import permutations, product

from check_move_to_leaf import numbers
from check_rank_three_small import graphs


def penalties(n, edges, x):
    # Every transition costs one, including C. Record which correction
    # to make at each independent endpoint.
    full, bit = (1 << n)-1, 1 << x
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    jumps = [(1 << i | 1 << j, 1 << k)
             for j in range(n) for i, k in permutations(adj[j], 2)]
    pairs = [1 << i | 1 << j for i, j in edges]
    independent = {s for s in range(full+1) if all(s & p != p for p in pairs)}
    top = max(s.bit_count() for s in independent if not s & bit)
    # Occupancy, first D, any D or L, any C, word exactly U.
    start = full, False, False, False, False
    cost = {start: 0}
    todo = deque(cost)
    small = [10*n]*4
    while todo:
        state = todo.popleft()
        s, first, dl, fill, only_u = state
        h = cost[state]
        if s in independent:
            exact = only_u and not s & bit
            values = (h+(not first), h, h+(not dl and not fill),
                      h-(fill and first)+(not dl and not fill and not exact))
            small = list(map(min, small, values))
        if h > max(small):
            continue

        def add(q):
            if q not in cost:
                cost[q] = h+1
                todo.append(q)

        for take, put in jumps:
            if s & (take | put) == take:
                add((s ^ take ^ put, first, dl, fill, only_u))
        if s & bit:
            add((s ^ bit, first or not h, True, fill, False))
            for j in adj[x]:
                v = 1 << j
                add((s ^ bit ^ v, first, dl or not s & v, fill, not h))
        else:
            add((s | bit, first, dl, True, False))
    return top, small


def fork(n, edges, x, size):
    extra = [(x, n)]
    if size > 1:
        extra.append((n, n+1))
    if size > 2:
        extra.append((n+int(size == 4), n+2))
    if size == 4:
        extra.append((n+1, n+3))
    root = n+(0, 1, 1, 2)[size-1]
    return numbers(n+size, edges+extra, root)


def test():
    hits, costs = [Counter() for _ in range(4)], [Counter() for _ in range(4)]
    roots = 0
    for n, edges in graphs(7):
        for x in range(n):
            a, m, _ = numbers(n, edges, x)
            avoid, q = penalties(n, edges, x)
            t = a-avoid
            assert t in (0, 1)
            for i, (offset, gain) in enumerate(zip((0, 1, 1, 2), (1-t, 1, 2, 3-t))):
                bigger, total, _ = fork(n, edges, x, i+1)
                assert bigger == a+gain and total >= q[i]+offset and q[i] >= m
                hits[i][total-q[i]-offset] += 1
                costs[i][q[i]-m] += 1
            roots += 1
    print('roots', roots)
    for i, (gaps, shifts) in enumerate(zip(hits, costs), 1):
        print(i, 'costs', sorted(shifts.items()), 'gaps', sorted(gaps.items()))
    # A singleton X allows no first projected letter at all.
    assert fork(1, [], 0, 3) == (3, 1, 0)
    assert fork(1, [], 0, 4) == (3, 2, 0)


def products():
    cases = [(1, [], 0, 0)]
    for n, e in graphs(4):
        for x in range(n):
            cases.append((n, e, x, numbers(n, e, x)[2]))
    counts = Counter()
    for k in range(1, 4):
        for terms in product(cases, repeat=k):
            if sum(p[0] for p in terms) > 7:
                continue
            n, edges, d = 1, [], 0
            for m, e, x, value in terms:
                edges.extend((i+n, j+n) for i, j in e)
                edges.append((0, x+n))
                n += m
                d += value
            _, _, bigger = fork(n, edges, 0, 4)
            assert bigger >= d
            counts[k, bigger-d] += 1
    print('products', counts.total(), sorted(counts.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    test()
    products()
