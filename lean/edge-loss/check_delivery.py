"""Check pendant-path delivery by exhaustive legal moves (Python 3.12, no -O)."""

from collections import Counter
from itertools import combinations, permutations

if not __debug__:
    raise RuntimeError("run without -O to enable the assertions")


def mask(vertices):
    return sum(1 << v for v in vertices)


def moves(s, edges, near, r):
    """Spares 0..s-1, port s, tip s+r. A triangle also permits jumps."""
    adj = [set() for _ in range(s + r + 1)]
    for a, b in edges + [(i, s) for i in range(s) if near >> i & 1] + [
        (i, i + 1) for i in range(s, s + r)
    ]:
        adj[a].add(b)
        adj[b].add(a)
    # Different middle vertices can give the same occupancy transition.
    return {(mask((a, b)), mask((a, b, c)))
            for b, ns in enumerate(adj) for a, c in permutations(ns, 2)}


def solve(s, edges, near, r, *, twins=False):
    """Maximum tip withdrawals. No reachability test prunes the search."""
    jumps = moves(s, edges, near, r)
    tip = 1 << (s + r)
    if twins:
        # Only for the 19-spare clique. Each permutation within 0..6 or
        # within 7..18 is an automorphism fixing the port and the arm.
        assert (s, len(edges), near, r) == (19, 171, 127, 3)

        def rep(p):
            a = (p & 127).bit_count()
            b = (p >> 7 & 4095).bit_count()
            return p >> 19 << 19 | ((1 << a) - 1) | ((1 << b) - 1) << 7

        states = [((1 << a) - 1) | ((1 << b) - 1) << 7 | (tail << 19)
                  for a in range(8) for b in range(13) for tail in range(16)]
        best = {}
    else:
        states = range(2 * tip)
        best = [0] * len(states)
    # Both jumping and withdrawing remove one peg. Even when the tip
    # is occupied we consider every legal jump as well as withdrawal.
    for p in sorted(states, key=int.bit_count):
        result = 1 + best[p ^ tip] if p & tip else 0
        for pair, triple in jumps:
            if p & triple == pair:
                q = p ^ triple
                score = best[rep(q) if twins else q]
                if score > result:
                    result = score
        best[p] = result
    return best


def matching(s, edges):
    # Either the first occupied vertex is unmatched, or choose its mate.
    out = [0] * (1 << s)
    for p in range(1, len(out)):
        x = p & -p
        out[p] = out[p ^ x]
        for i, j in edges:
            y = 1 << j
            if x == 1 << i and p & y:  # edges listed with i < j
                out[p] = max(out[p], 1 + out[p ^ x ^ y])
    return out


def supply(s, edges, near):
    for b in range(1, near.bit_count() // 2 + 1):
        # Suffices to test sets of size exactly b. They may overlap.
        sets = list(map(set, combinations(range(s), b)))
        if all(any((i in a and j in d) or (i in d and j in a) for i, j in edges)
               for a in sets for d in sets):
            yield b


F = [0, 1]
for _ in range(7):
    F.append(F[-1] + F[-2])


def check(s, edges, near, counts):
    match = matching(s, edges)
    margins = list(supply(s, edges, near))
    clique = len(edges) == s * (s - 1) // 2
    cone = near == (1 << s) - 1
    for r in range(5):
        answers = solve(s, edges, near, r)
        counts["boards"] += 1
        counts["positions"] += len(answers)
        if cone:
            counts["cone"] += len(answers)
        if clique:
            counts["port clique"] += len(answers)
        for tail in range(1 << (r + 1)):
            levels = [i + 1 for i in range(r + 1) if tail >> i & 1]
            m, v, z = (sum(F[i + j] for i in levels) for j in (2, 3, 0))
            for a in range(1 << s):
                p = tail << s | a
                t = answers[p]
                mass = m + a.bit_count()
                value = v + a.bit_count() + (a & near).bit_count()
                reserve = z + match[a]
                upper = mass // F[r + 3]
                price = value // F[r + 4]
                stock = reserve // F[r + 1]
                assert t <= min(upper, price, stock), (s, edges, near, r, p, t)
                if clique:
                    assert t == min(upper, price), (s, edges, near, r, p, t)
                if cone:
                    assert t == min(upper, stock), (s, edges, near, r, p, t)
                for b in margins:
                    low = min((mass - 3*b) // F[r + 3], (value - 4*b) // F[r + 4])
                    counts["supply"] += 1
                    counts["positive lower bound"] += int(low > 0)
                    assert low <= t, (s, edges, near, r, p, b, t)


def examples():
    # NoPagoda: two triangles, two isolated spares. A fractional matching
    # of size 3 (half of each triangle edge) beats the integral maximum 2.
    triangles = list(combinations(range(3), 2)) + list(combinations(range(3, 6), 2))
    assert matching(8, triangles)[255] == 2
    assert solve(8, triangles, 255, 3)[255] == 0

    # GoldenTests: the losing partition (7,0)+(0,12) and the winning
    # repartition (4,5)+(3,7) use the very same spare vertices.
    ans = solve(19, list(combinations(range(19), 2)), 127, 3, twins=True)
    cases = [(7, 0), (0, 12), (4, 5), (3, 7)]
    assert [ans[(1 << a) - 1 | ((1 << b) - 1) << 7] for a, b in cases] == [0, 0, 1, 1]
    print("NoPagoda: 0; GoldenTests: 0, 0, 1, 1")


if __name__ == "__main__":
    counts = Counter()
    for s in range(1, 5):
        pairs = list(combinations(range(s), 2))
        for g in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if g >> i & 1]
            for near in range(1, 1 << s):
                check(s, edges, near, counts)
    assert counts["boards"] == 5115 and counts["positions"] == 981708
    print("Exhaustive:", dict(counts))
    # A non-cone, non-clique satisfying Supply with b = 3.
    counts = Counter()
    check(7, [e for e in combinations(range(7), 2) if e != (0, 1)], 63, counts)
    assert counts["positive lower bound"] > 0
    print("Extra:", dict(counts))
    examples()
