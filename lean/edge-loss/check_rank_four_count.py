"""Count rooted isomorphism classes passing the tests of RankFourSize.md.

Input: the 17 kernels output by check_rank_four_kernels.py.
The game is not evaluated. The small check precedes the order cutoff.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from operator import itemgetter
import sys

from check_rank_four_parity import mandatory
from check_rank_four_size import obstructions


def actions(n, edges):
    # Include all permutations within each parallel class.
    for p in permutations(range(n)):
        image = [tuple(sorted((p[u], p[v]))) for u, v in edges]
        if sorted(image) != edges:
            continue
        choices = [[j for j, f in enumerate(edges) if f == e] for e in image]
        for q in product(*choices):
            if len(set(q)) == len(q):
                yield p, q


def orbits(q):
    todo = set(range(len(q)))
    result = []
    while todo:
        i = min(todo)
        orbit = []
        while i in todo:
            todo.remove(i)
            orbit.append(i)
            i = q[i]
        result.append(tuple(orbit))
    return tuple(result)


def invariant(mask, parts):
    return all((mask >> j & 1) == (mask >> part[0] & 1)
               for part in parts for j in part[1:])


@cache
def choices(length, short, parity, cap, role, tiny):
    # Zeros at parallel edges are handled by inclusion-exclusion below.
    if role == "plain":
        values = [length*h for h in range(cap+1)
                  if (h <= 5) == short and (parity is None or h % 2 == parity)]
    else:
        assert length == 1
        values = [a+b+1 for a in range(cap+1) for b in range(cap+1)
                  if (max(a, b) <= 5) == short and (role != "swap" or a == b)
                  and (parity is None or (a+b+1) % 2 == parity)]
    if tiny:
        # Bound each original edge by two inner vertices.
        values = [total for total in values if total <= 2*length]
    return tuple(sorted(Counter(values).items()))


@cache
def multiply(factors):
    if not factors:
        return ((0, 1),)
    poly = Counter()
    for a, x in factors[-1]:
        for b, y in multiply(factors[:-1]):
            poly[a+b] += x*y
    return tuple(sorted(poly.items()))


def fixed(n, edges, action, masks, words, cap, tiny):
    p, q = action
    parts = orbits(q)
    roots = []
    vertices = sum(x == y for x, y in enumerate(p))
    if vertices:
        roots.append((-1, "plain", vertices))
    for i, (u, v) in enumerate(edges):
        if q[i] == i:
            roots.append((i, "swap" if p[u] == v else "keep", 1))

    # For each chosen pair of parallel edges require both lengths zero,
    # hence their entire orbits zero, and alternate signs.
    pairs = [(i, j) for i, j in combinations(range(len(edges)), 2)
             if edges[i] == edges[j]]
    terms = []
    for k in range(len(pairs)+1):
        for bad in combinations(pairs, k):
            force = {i for pair in bad for i in pair}
            terms.append(((-1)**k, [bool(force.intersection(part)) for part in parts]))

    total = Counter()
    for bits in masks:
        if not invariant(bits, parts):
            continue
        for word in words:
            if word is not None and not invariant(word, parts):
                continue
            for root, kind, count in roots:
                factors = []
                for part in parts:
                    j = part[0]
                    parity = None if word is None else word >> j & 1
                    role = kind if j == root else "plain"
                    factors.append(choices(len(part), bits >> j & 1, parity, cap, role, tiny))
                if not all(factors):
                    continue
                for sign, zero in terms:
                    if any(z and f[0][0] != 0 for z, f in zip(zero, factors)):
                        continue
                    use = tuple(sorted(f for z, f in zip(zero, factors) if not z))
                    for size, number in multiply(use):
                        total[n+size] += count*sign*number
    assert all(v >= 0 for v in total.values())
    return total


def count(n, edges, group, patterns, *, tiny=False):
    pairs = obstructions(n, edges)
    masks = [s for s in range(1 << len(edges)) if any(s & b == b for b in pairs)]
    result = Counter()
    for residue in ([0] if tiny else range(5)):
        cap = 2 if tiny else 10+residue
        sums = Counter()
        for action in group:
            sums.update(fixed(n, edges, action, masks, patterns, cap, tiny))
        for v, objects in sums.items():
            assert objects % len(group) == 0
            if objects and (tiny or (v >= 16 and v % 5 == residue)):
                result[v] = objects // len(group)
    return result


def kernels():
    for i, line in enumerate(sys.stdin, 1):
        if i not in (9, 13, 14, 15, 17):
            continue
        deg, code, good, _ = line.strip().split(" | ")
        n = len(deg)
        edges = [tuple(map(int, e)) for e in code.split()]
        group = list(actions(n, edges))
        patterns = [None]
        if good != "-":
            required = sum(1 << int(v) for v in good)
            patterns = [p for p in range(1 << len(edges))
                        if mandatory(n, edges, p)[1] & required == required]
        yield i, n, edges, group, patterns


def compositions(total, length):
    # Weak compositions by bars among stars.
    for bars in combinations(range(total+length-1), length-1):
        cuts = (-1,)+bars+(total+length-1,)
        yield tuple(b-a-1 for a, b in zip(cuts, cuts[1:]))


def representatives(n, edges, group, patterns, order=None):
    """For tiny edges (h<=2), or an entire fixed order, directly enumerate
    length tuples up to isomorphism and take one root from each orbit."""
    from check_rank_four_size import cactus

    m = len(edges)
    duplicate = [(i,j) for i,j in combinations(range(m), 2) if edges[i] == edges[j]]
    nongood = {s for s in range(1 << m) if not cactus(edges, s)}
    permute = [(itemgetter(*q), p, q) for p, q in group]
    tuples = product(range(3), repeat=m) if order is None else compositions(order-n, m)
    for h in tuples:
        if any(h[i] == h[j] == 0 for i, j in duplicate):
            continue
        parity = sum((v & 1) << j for j, v in enumerate(h))
        if patterns != [None] and parity not in patterns:
            continue
        stabilizer = []
        for get, p, q in permute:
            image = get(h)
            if image < h:
                break
            if image == h:
                stabilizer.append((p, q))
        else:
            size = n+sum(h)
            cap = 10+size % 5
            short = sum(1 << j for j, v in enumerate(h) if v <= 5)
            long = [j for j, v in enumerate(h) if v > cap]
            if short in nongood and not long:
                for r in range(n):
                    if all(p[r] >= r for p, q in stabilizer):
                        yield h, r
            v = n
            for j, (a, b) in enumerate(edges):
                if (not long or long == [j]) and all(q[j] >= j for p, q in stabilizer):
                    swap = any(p[a] == b and q[j] == j for p, q in stabilizer)
                    for left in range(h[j]):
                        right = h[j]-1-left
                        if max(left, right) > cap or swap and left > right:
                            continue
                        mask = short | ((1 << j) if max(left, right) <= 5 else 0)
                        if mask in nongood:
                            yield h, v+left
                v += h[j]


def main():
    total = at16 = 0
    found = {}
    for row, n, edges, group, patterns in kernels():
        args = n, edges, group, patterns
        nums = count(*args)
        small = count(*args, tiny=True)
        assert small == Counter(n+sum(h) for h, root in representatives(*args))
        assert nums[16] == sum(1 for _ in representatives(*args, order=16))
        print(row, len(group), small.total(), nums[16], max(nums), nums[max(nums)],
              nums.total(), flush=True)
        found[row] = max(nums)
        total += nums.total()
        at16 += nums[16]
    assert found == {9: 84, 13: 89, 14: 89, 15: 94, 17: 99}
    print("total", total, "order 16", at16)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    main()
