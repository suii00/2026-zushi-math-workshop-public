"""Check Contacts.md directly on small graphs. No tables of root words."""
from functools import cache
from itertools import combinations_with_replacement, permutations, product

from check_leaf import bits, solve
from check_three import positions


def refilled(adj, board, p):
    # U, any number of ordinary jumps, C, any number of ordinary jumps.
    moves = [(a | b, c) for b in bits(board) for a in bits(adj[b] & board)
             for c in bits(adj[b] & board & ~a)]

    @cache
    def visit(mask, used):
        free = all(not adj[v] & mask for v in bits(mask))
        result = mask.bit_count() if used and free else -1
        if not used and not mask & p:
            result = max(result, visit(mask | p, True))
        for source, target in moves:
            if source & mask == source and not target & mask:
                result = max(result, visit(mask ^ source ^ target, used))
        return result

    r = max(visit(board ^ p ^ a, False) for a in bits(adj[p] & board))
    assert r >= 0
    return r


def inspect(arms):
    n = 2
    edges = [(0, 1)]
    boards = []
    for size, inner, contacts in arms:
        edges.extend((n + a, n + b) for a, b in inner)
        edges.extend((1, n + v) for v in contacts)
        boards.append(((1 << size) - 1) << n)
        n += size
    adj = positions(n, edges)
    alpha, tau, slack, f, m, d = solve(adj, (1 << n) - 1, 1, True)
    eq = 2 * d == tau
    choices = []
    for b in boards:
        rows = []
        for p in bits(adj[2] & b):
            a, t, s, u, v, kernel = solve(adj, b, p, False)
            r = refilled(adj, b, p)
            rows.append((s, t + 2 * (u - a), t + 2 * (r - a)))
            if eq:
                assert kernel & p and s == 0 and u - v == 1 - t % 2
                if t % 2:
                    assert (adj[p] & b).bit_count() == 1
                    if a == t + 1:
                        assert b.bit_count() == 3 and r == u + 1
        choices.append(rows)
    checked = tight = 0
    for z in product(*choices):
        for i, j, k in permutations(range(3)):
            lower = z[k][0] + z[i][2] + z[j][1]
            assert slack >= lower
            checked += 1
            tight += slack == lower
    return checked, tight, eq, (n, alpha, tau, f, m, d)


def paths(k, r, s):
    # The first r paths are attached by both ends, plus s isolated leaves.
    n = 2 + 3 * k + s
    edges = [(0, 1)] + [(1, 2 + 3 * k + i) for i in range(s)]
    for i in range(k):
        a = 2 + 3 * i
        edges.extend([(1, a), (a, a + 1), (a + 1, a + 2)])
        if i < r:
            edges.append((1, a + 2))
    adj = positions(n, edges)
    alpha, tau, _, _, m, d = solve(adj, (1 << n) - 1, 1, True)
    assert alpha == 1 + 2 * k + s and tau == k + 1
    if k == 1:
        assert (d == 1) == (r + s > 0)
    elif k % 2:
        assert (2 * d == tau) == (r == 0)
        if r:
            assert m >= s + (3 * k + 1) // 2
    return d


def main():
    edge = [(0, 1)]
    path = edge + [(1, 2)]
    triangle = path + [(0, 2)]
    leaf = path + [(2, 3), (3, 4), (4, 1)]
    choices = [(2, edge, c) for c in [(0,), (0, 1)]]
    choices += [(3, path, c) for c in [(0,), (1,), (0, 1), (0, 2), (0, 1, 2)]]
    choices += [(3, triangle, c) for c in [(0,), (0, 1), (0, 1, 2)]]
    choices += [(5, leaf, (0,))]
    cases = checks = tight = same = 0
    for arms in combinations_with_replacement(choices, 3):
        if sum(a[0] for a in arms) > 11:
            continue
        num, ties, eq, _ = inspect(arms)
        cases += 1
        checks += num
        tight += ties
        same += eq
    print("triples", cases, checks, tight, same)
    for r in range(4):
        arms = [(3, path, (0, 2))] * r + [(3, path, (0,))] * (3 - r)
        print("paths", r, *inspect(arms)[3])
    for k, s in [(1, 0), (1, 1), (1, 2), (3, 0), (3, 1), (5, 0)]:
        print("d", k, s, *(paths(k, r, s) for r in range(k + 1)))


if __name__ == "__main__":
    main()
