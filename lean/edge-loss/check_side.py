"""Check the mixed-side obstruction. Run with python3.12 -B check_side.py.

For each size of the two ordered parts, test all labelled edge subsets.
Also fix three vertices in each part of K(5,5) whose union M is independent,
and require a perfect matching inside the four remaining vertices. This
last experiment exercises the two-edge opening at its smallest balanced
order with strict inequality between the independence number and part size.
"""

from collections import Counter
from functools import cache
from itertools import product


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def inspect(adj, n, left, mask, restricted, tally):
    full = (1 << n) - 1
    seen = todo = 1
    while todo:
        a = todo & -todo
        todo ^= a
        todo |= adj[a] & ~seen
        seen |= adj[a]
    if seen != full:
        return

    @cache
    def independent_size(p):
        if not p:
            return 0
        a = p & -p
        return max(independent_size(p ^ a), 1 + independent_size((p ^ a) & ~adj[a]))

    alpha = independent_size(full)
    if restricted and alpha != 6:
        return
    tally["connected"] += 1

    @cache
    def score(p):
        # No symmetry reduction. Consider every oriented jump. A higher
        # value is impossible once alpha has been achieved.
        best = 0
        for b in bits(p):
            landing = adj[b] & ~p
            if landing:
                for a in bits(adj[b] & p):
                    for c in bits(landing):
                        best = max(best, score(p ^ a ^ b ^ c))
                        if best == alpha:
                            return best
        return best or p.bit_count()

    @cache
    def matching(p):
        if not p:
            return 0
        a = p & -p
        return max([matching(p ^ a)] +
                   [1 + matching(p ^ a ^ b) for b in bits(adj[a] & p)])

    target = 2 * alpha - n + 1
    value = max(score(full ^ x) for x in bits(full))
    assert target <= value <= alpha
    if alpha == n - left:
        return
    tally["both_sides_needed"] += 1
    covers = [full ^ m for m in range(1 << n)
              if m.bit_count() == alpha and independent_size(m) == alpha]
    nu = min(map(matching, covers))
    tally["minimum_matching_two"] += nu == 2
    assert value + max(0, nu - 2) >= target
    # A hole outside a specified maximum independent set is stronger.
    if any(max(score(full ^ x) for x in bits(c)) < target for c in covers):
        if not tally["hole_restriction_fails"]:
            print("witness", n, left, mask, alpha, covers,
                  tuple(score(full ^ x) for x in bits(full)))
        tally["hole_restriction_fails"] += 1


def check(n, restricted=False):
    tally = Counter()
    for left in range(1, n // 2 + 1):
        if restricted and left != 5:
            continue
        edges = list(product(bits((1 << left) - 1), bits(((1 << n) - 1) ^ ((1 << left) - 1))))
        if restricted:
            # Positions 0,1,2 and 5,6,7 are in M.
            edges = [(x, y) for x, y in edges if x >= 8 or y >= 256]
        for mask in range(1 << len(edges)):
            if mask.bit_count() < n - 1:
                continue
            adj = {x: 0 for x in bits((1 << n) - 1)}
            for i, (x, y) in enumerate(edges):
                if mask & (1 << i):
                    adj[x] |= y
                    adj[y] |= x
            if restricted and not ((adj[8] & 256 and adj[16] & 512) or
                                   (adj[8] & 512 and adj[16] & 256)):
                continue
            inspect(adj, n, left, mask, restricted, tally)
    print(n, dict(tally), flush=True)
    return tuple(tally[k] for k in ("connected", "both_sides_needed",
                                    "minimum_matching_two", "hole_restriction_fails"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    assert [check(n) for n in range(2, 9)] == [
        (1, 0, 0, 0), (1, 0, 0, 0), (6, 0, 0, 0), (20, 0, 0, 0),
        (271, 9, 0, 9), (2007, 12, 0, 12), (51204, 2479, 0, 31)]
    assert check(10, restricted=True) == (4303, 4303, 1183, 0)
