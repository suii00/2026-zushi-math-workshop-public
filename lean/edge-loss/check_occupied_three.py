"""All small auxiliary boards for OccupiedThree.md. Python 3.12."""
from functools import cache
from itertools import permutations

from check_assigned_hole_small import connected_coloured, graphs, vertices


def alpha(adj):
    @cache
    def visit(p):
        if not p:
            return 0
        v = p & -p
        q = p ^ v
        return max(visit(q), 1 + visit(q & ~adj[v.bit_length()-1]))
    return visit((1 << len(adj))-1)


def can_finish(adj, vacancy, forbidden=0):
    """Is an independent subset of >=2 pegs avoiding forbidden reachable?"""
    moves = [(1 << i | 1 << j, 1 << k) for j, row in enumerate(adj)
             for i, k in permutations(vertices(row), 2)]

    @cache
    def good(p):
        if p.bit_count() < 2:
            return False
        for ab, c in moves:
            if ab & p == ab and not c & p and good(p ^ ab ^ c):
                return True
        return not p & forbidden and all(not (adj[i] & p) for i in vertices(p))
    result = good(((1 << len(adj))-1) ^ (1 << vacancy))
    good.cache_clear()
    return result


def extend(adj, contacts, extra):
    """Append the hole z and extra occupied vertices adjacent only to z."""
    n = len(adj)
    rows = [adj[i] | ((contacts >> i & 1) << n) for i in range(n)]
    rows.append(contacts | (((1 << extra)-1) << (n+1)))
    return tuple(rows + [1 << n] * extra)


def check(n):
    reps = weight = three = orientations = no_direct = four = choices = 0
    for adj, size in graphs(n):
        reps += 1
        weight += size
        a = alpha(adj)
        if a == 3:
            three += 1
            possible = [can_finish(adj, i) for i in range(n)]
            for x in range(n):
                orientations += 1
                if not possible[x] and not any(possible[j] for j in vertices(adj[x])):
                    raise ValueError(("no orientation", adj, x))
            for contacts in range(1, 1 << n):
                if any(possible[s] for x in vertices(contacts) for s in vertices(adj[x])):
                    continue
                no_direct += 1
                one = extend(adj, contacts, 1)
                two = extend(adj, contacts, 2)
                if not can_finish(one, n, 1 << (n+1)):
                    raise ValueError(("one", adj, contacts))
                if not can_finish(two, n, 7 << n):
                    raise ValueError(("two", adj, contacts))
        if a == 4:
            four += 1
            for contacts in range(1, 1 << n):
                choices += 1
                if not can_finish(extend(adj, contacts, 0), n):
                    raise ValueError(("free", adj, contacts))
    if 2*weight != connected_coloured(n):
        raise ValueError(("count", n, weight))
    print(n, reps, weight, three, orientations, no_direct, four, choices)


if __name__ == "__main__":
    for size in range(4, 9):
        check(size)
