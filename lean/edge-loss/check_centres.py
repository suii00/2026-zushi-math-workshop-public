"""Run python3.12 -B check_centres.py in this directory. No external packages."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations


def points(mask):
    while mask:
        v = mask & -mask
        yield v
        mask -= v


def neighbours(adj, x):
    result = 0
    for v in points(x):
        result |= adj[v]
    return result


def boards(n, tau):
    # Fix a vertex cover C on the first tau points and an independent M elsewhere.
    # Each member of M has a nonempty neighbourhood in C. Sort them, quotient C by S_tau.
    vertices = tuple(1 << i for i in range(tau))
    full, c = (1 << n) - 1, (1 << tau) - 1
    edges = list(combinations(vertices, 2))
    permutations_c = []
    for order in permutations(vertices):
        move = [sum(order[j] for j in range(tau) if mask >> j & 1)
                for mask in range(c + 1)]
        permutations_c.append(move)
    for masks in combinations_with_replacement(range(1, c + 1), n - tau):
        if any(tuple(sorted(move[x] for x in masks)) < masks for move in permutations_c):
            continue
        touching = [x for x in range(1, c + 1)
                    if sum(bool(y & x) for y in masks) < x.bit_count()]
        if any(x.bit_count() == 1 for x in touching):
            continue
        for edge_code in range(1 << len(edges)):
            if not edge_code and n - tau < tau:
                continue
            adj = {v: 0 for v in points(full)}
            for e, (u, v) in enumerate(edges):
                if edge_code >> e & 1:
                    adj[u] |= v
                    adj[v] |= u
            # Replacing the neighbours of an independent subset of C cannot enlarge M.
            if any(not neighbours(adj, x) & x for x in touching):
                continue
            for m, mask in zip(points(full ^ c), masks, strict=True):
                adj[m] = mask
                for x in points(mask):
                    adj[x] |= m
            reach = 1
            while (after := reach | neighbours(adj, reach)) != reach:
                reach = after
            if reach == full:
                yield adj, masks, edge_code


def reaches(adj, target):
    full = (1 << len(adj)) - 1

    @cache
    def play(occ):
        for b in points(occ):
            left, right = adj[b] & occ, adj[b] & ~occ
            if left and right:
                if occ.bit_count() <= target:
                    return False
                for a in points(left):
                    for c in points(right):
                        if play(occ ^ (a | b | c)):
                            return True
        return all(not occ & adj[b] for b in points(occ)) and occ.bit_count() >= target

    return any(play(full ^ v) for v in points(full))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for n in range(6, 11):
        for tau in range(3, min(n // 2, 4 if n < 10 else 3) + 1):
            count = Counter()
            exceptions = []
            target = n - tau - tau // 2
            assert target == n - 2 * tau + 2
            for adj, masks, code in boards(n, tau):
                count['all'] += 1
                count['independent'] += not code
                if not reaches(adj, target):
                    assert reaches(adj, target - 1)
                    exceptions.append((masks, code))
            print(n, tau, dict(count), len(exceptions), exceptions[:10], flush=True)


if __name__ == '__main__':
    main()
