"""Independent exact plays on small boards for OwnerArcs.md."""
from functools import cache
from itertools import product

from check_simplicial_pairs_small import bits, clique, numbers


def partitions(items):
    """Place outgoing arcs on disjoint pairs and choose one end per arc."""
    if not items:
        yield ()
        return
    head, *tail = items
    for parts in partitions(tail):
        yield (((head,), ()),) + parts
        for i, p in enumerate(parts):
            q = (p[0] + (head,), p[1])
            yield parts[:i] + (q,) + parts[i+1:]
            q = (p[0], p[1] + (head,))
            yield parts[:i] + (q,) + parts[i+1:]


def roots(k, owners, split):
    n = 3*k + 2*sum(map(len, owners))
    vertices = [1 << i for i in range(n)]
    adj = dict.fromkeys(vertices, 0)
    targets = []
    for i in range(k):
        a, b, c = vertices[3*i:3*i+3]
        clique(adj, (a, c))
        clique(adj, (b, c))
    it = iter(vertices[3*k:])
    for i, groups in enumerate(owners):
        a, b, c = vertices[3*i:3*i+3]
        tips = [a]
        for p in groups:
            x, y = next(it), next(it)
            if i == split:
                assert len(groups) == 1
                clique(adj, (a, x))
                clique(adj, (b, c, y))
                clique(adj, (x, y))
            else:
                tips.extend((x, y))
            for u, branch in zip((x, y), p):
                if branch:
                    targets.append(u)
                for v in branch:
                    clique(adj, (u, vertices[3*v+2]))
        clique(adj, tips)
    full = sum(adj)
    alpha, nu = numbers(adj, full)
    assert alpha == 2*k and n-alpha-nu == (n-3*k)//2
    moves = {(a+b, c) for b in adj for a in bits(adj[b])
             for c in bits(adj[b]-a)}

    @cache
    def play(m):
        return max((play(m-p+q) for p, q in moves if m & (p | q) == p),
                   default=m.bit_count())

    values = [play(full-x) for x in targets]
    play.cache_clear()
    assert min(values)*2 >= alpha
    return n, values


def test(k, edges):
    boards = holes = gap3 = 0
    gains = []
    for directions in product((0, 1), repeat=k-1):
        adj = [[] for _ in range(k)]
        received = set()
        for e, d in zip(edges, directions):
            adj[e[d]].append(e[1-d])
            received.add(e[1-d])
        for owners in product(*(partitions(u) for u in adj)):
            allowed = [i for i, p in enumerate(owners)
                       if len(p) == 1 and i not in received]
            for split in [-1] + allowed:
                n, values = roots(k, owners, split)
                boards += 1
                holes += len(values)
                gap3 += (n == 3*k + 6)
                gains.extend(f-k for f in values)
    print(k, edges, boards, holes, gap3, min(gains), max(gains))


for k in (2, 3, 4):
    test(k, [(i, i+1) for i in range(k-1)])
test(4, [(0, i) for i in range(1, 4)])
