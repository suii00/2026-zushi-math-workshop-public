"""Exceptional single-hole positions and their repairs for OneThird.md."""
from check_occupied_three import alpha, can_finish, extend, graphs, vertices


def repair(adj, contacts, steps):
    """Keep a peg and a neighbouring vacancy for the new assignment."""
    n = len(adj)
    v = steps[0][1]
    for extra in (1, 2):
        edges = extend(adj, contacts, extra)
        pegs = set(range(n + extra + 1)) - {n}
        moves = steps + ([(n+2, n, v)] if extra == 2 else [])
        for a, b, c in moves:
            assert a in pegs and b in pegs and c not in pegs
            assert edges[b] >> a & 1 and edges[b] >> c & 1
            pegs = (pegs - {a, b}) | {c}
        assert len(pegs) == 2
        assert not any(pegs.intersection(vertices(edges[i])) for i in pegs)
        if extra == 2:
            assert pegs <= set(range(n))
        else:
            assert n in pegs and n+1 not in pegs
            assert pegs.intersection(vertices(edges[v])) == {n}


def verify():
    found = set()
    checks = repairs = 0
    for n in (4, 5, 6):
        for adj, _ in graphs(n):
            if alpha(adj) != 3:
                continue
            good = [can_finish(adj, i) for i in range(n)]
            for links in range(1, 1 << n):
                checks += 1
                if any(good[s] for v in vertices(links) for s in vertices(adj[v])):
                    continue
                assert all(good[v] for v in vertices(links))
                v = min(vertices(links))
                a, = vertices(adj[v])
                b, = set(vertices(adj[a])) - {v}
                if n == 5:
                    c, d = sorted(set(vertices(adj[b])) - {a})
                    assert adj[c] == adj[d] == 1 << b and links == 1 << v
                    moves = [(a, v, n), (c, b, a)]
                    found.add("tree")
                else:
                    assert n == 6
                    c, = set(vertices(adj[b])) - {a}
                    d, = set(vertices(adj[c])) - {b}
                    e, = set(vertices(adj[d])) - {c}
                    assert adj[e] == 1 << d and links in (1 << v, 1 << v | 1 << e)
                    moves = [(a, v, n), (c, b, a), (e, d, c)]
                    found.add("path" + str(links.bit_count()))
                repair(adj, links, moves + [(n+1, n, v), (a, v, n)])
                repairs += 2
    assert found == {"tree", "path1", "path2"}
    print(checks, repairs, sorted(found))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    verify()
