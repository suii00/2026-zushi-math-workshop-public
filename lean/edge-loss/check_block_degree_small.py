"""Check BlockDegree.md and BlockCharge.md on induced boards and occupations."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from check_unicyclic_small import solve_component


def bits(x):
    while x:
        b = x & -x
        x -= b
        yield b


def inspect(n, edges, counts, general):
    full = (1 << n)-1
    adj = {u: 0 for u in bits(full)}
    for i, j in edges:
        u, v = 1 << i, 1 << j
        adj[u] |= v
        adj[v] |= u

    @cache
    def components(mask):
        found = []
        while mask:
            b = mask & -mask
            seen = 0
            while b:
                v = b & -b
                seen |= v
                b = (b | (adj[v] & mask)) & ~seen
            found.append(seen)
            mask ^= seen
        return tuple(found)

    if len(components(full)) != 1:
        return
    high = sum(any((adj[x] & part).bit_count() > 3
                   for part in components(full ^ x)) for x in adj)
    if not general and high:
        return

    @cache
    def charge(s):
        return max((charge(s ^ x) + any((adj[x] & part).bit_count() >= 4
                                        for part in components(s ^ x))
                    for x in bits(s)), default=0)

    budget = charge(full) if general else 0
    if general:
        rank = len(edges)-n+1
        assert budget <= high and 3*budget <= rank and budget <= max(0, n-4)
        counts["positive"] += budget > 0
        counts["strict"] += budget < min(high, rank//3)
        if len(edges) == n*(n-1)//2:
            assert budget == max(0, n-4)

    counts["boards"] += 1
    counts["large degree"] += max(v.bit_count() for v in adj.values()) > 3
    valid = {p for p in range(full+1) if all(not adj[v] & p for v in bits(p))}
    alpha = [max(p.bit_count() for p in valid if not p & ~s) for s in range(full+1)]

    jumps = [(a | b, c) for b in adj for a, c in permutations(bits(adj[b]), 2)]

    @cache
    def play(p):
        return max((play(p ^ take ^ put) for take, put in jumps
                    if p & (take | put) == take), default=p.bit_count())

    for x in adj:
        k = 3 if adj[x].bit_count() == 1 else (
            4 if len(components(full ^ x)) > 1 or adj[x].bit_count() >= 3 else 5)
        assert 3*(alpha[full]-play(full ^ x)) <= n+2*budget+k
        counts["holes"] += 1
    play.cache_clear()

    def repair(x, z, side, other):
        # All missing edges run from z to side. An actual conflict determines
        # the first move. A second jump may be needed to remove its result.
        for s in valid:
            p = s | z
            if s & z or s & adj[z] & ~side or not s & adj[z]:
                continue
            for b in bits(s & adj[z]):
                for c in bits(adj[b] & (side if side.bit_count() > 1 else other)):
                    assert not p & c
                    new = (p ^ z ^ b) | c
                    obstacles = adj[c] & new
                    if not obstacles:
                        assert new in valid and (p & x or not new & x)
                        counts["single"] += 1
                    for u in bits(obstacles):
                        assert not new & b
                        done = (new ^ u ^ c) | b
                        assert done in valid and (p & x or not done & x)
                        counts["double"] += 1

    for x in adj:
        for h in components(full ^ x):
            d = full ^ h
            contacts = h & adj[x]
            if contacts.bit_count() == 1:
                continue
            found = 0
            for y in bits(contacts):
                for side in components(h ^ y):
                    if (contacts ^ y) & ~side:
                        continue
                    found += 1
                    q, r = h ^ side, d | side
                    a, b = alpha[d]-alpha[d ^ x], alpha[q]-alpha[q ^ y]
                    u = alpha[r]-alpha[r ^ x]
                    v = alpha[h]-alpha[h ^ y]
                    assert u <= a and v <= b
                    assert alpha[full] == alpha[d ^ x]+alpha[q ^ y]+alpha[side]+max(u, v)
                    assert alpha[full]-alpha[full ^ x] == u*(1-v)
                    assert alpha[r]+alpha[q]-u*b-alpha[full] == b*(1-u)*(1-v)
                    assert alpha[d]+alpha[h]-a*v-alpha[full] == (a-u)*(1-v)
                    if general:
                        mx = d == x and (adj[x] & side).bit_count() >= 3
                        my = q == y and (adj[y] & side).bit_count() >= 3
                        assert charge(full) >= charge(q)+charge(r)+my
                        assert charge(full) >= charge(d)+charge(h)+mx
                        if d == x and q == y:
                            assert charge(full) >= charge(side)+(mx or my)
                            counts["both"] += mx and my
                    if side.bit_count() == 1:
                        assert not (u or v)
                        repair(x, x, side, y)
                        counts["triangle"] += 1
                        continue
                    for z, block, bit in [(x, d, u), (y, q, v)]:
                        assert adj[z] & side
                        repair(x, z, side, 0)
                        if z == block:
                            assert general or (adj[z] & side).bit_count() <= 2
                            for k in bits(adj[z] & side):
                                t = alpha[side]-alpha[side ^ k]
                                assert bit+t <= 1
                                if adj[z] & side == k:
                                    assert bit+t == 1
                    counts["splits"] += 1
            assert found
    components.cache_clear()
    charge.cache_clear()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--general", action="store_true")
    general = parser.parse_args().general
    counts = Counter()
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        for k in range(n-1, len(pairs)+1):
            for edges in combinations(pairs, k):
                inspect(n, edges, counts, general)
    print(dict(counts))
    # Five complete graphs joined only at a vertex of degree fifteen.
    edges = [e for i in range(1, 16, 3) for e in combinations([0, i, i+1, i+2], 2)]
    for root in [0, 1]:
        a, m, d, _ = solve_component(16, edges, root)
        assert a == 5 and 3*d <= 16
        print("bouquet", root, a, m, d)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    main()
