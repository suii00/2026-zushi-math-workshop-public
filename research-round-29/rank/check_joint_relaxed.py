"""The common neighbour can be occupied at the end. Check small graphs."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations

from check_distance_small import boards


def check(n, g, hits):
    # The common neighbour is 0. Its initial vacancy is imposed.
    near = [set() for _ in range(n)]
    for a, b in g:
        near[a].add(b)
        near[b].add(a)
    masks = [sum(1 << a for a in v) for v in near]
    jumps = [(1 << i | 1 << j, 1 << k)
             for j in range(n) for i, k in permutations(near[j], 2)]
    pairs = [(1 << a) | (1 << b) for a, b in g]

    @cache
    def cost(s):
        if not any(s & e == e for e in pairs):
            return 0
        return 1+min(cost(s ^ a ^ b) for a, b in jumps if s & (a | b) == a)

    for s in range(2, 1 << n, 2):
        # Every occupied vertex has a vacant neighbour. This suffices
        # even without a connected spanning subgraph free of conflicts.
        if any(s >> j & 1 and not (masks[j] & ~s) for j in range(n)):
            continue
        active = [e for e in pairs if s & e == e]
        if not active or any(not (e & masks[0]) for e in active):
            continue
        candidates = [1 << a for a in near[0] if s >> a & 1]
        k = next(r for r in range(1, len(candidates)+1)
                 if any(all(e & sum(q) for e in active)
                        for q in combinations(candidates, r)))
        actual = cost(s)
        assert actual <= (4*k+2)//3, (n, g, s, k, actual)
        hits[k, actual] += 1


def main():
    hits = Counter()
    for n in range(2, 7):
        for g in boards(n):
            check(n, g, hits)
    print("pairs", hits.total(), sorted(hits.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
