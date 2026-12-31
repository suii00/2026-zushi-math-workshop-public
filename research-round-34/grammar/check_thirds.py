"""Exact certificate for joining two (7/3)-balanced binary derivation trees."""
from itertools import accumulate
from math import gcd

# Preorder. "." finishes a case. A number expands a leaf of the frontier.
# A triple branches on the sign of 7 times one span minus 3 times the other.
PROOF = """
0 ABD . 1 CBA CDE . 0 2 DCA . ABD . 1 CDE CBA . 4 FGH FED . 6 0 ABD .
4 EFH . 3 GFE . . 6 IHF . 0 ABD . 4 3 EFH . HGE . 7 GHI . . 4 FGH FED .
6 3 . 6 IHF . 3 FEC . 0 2 DCA . ABD . 7 GHI . . 3 2 DEG . GFD . 4 FGH
FED . 2 DCB DEF . 1 5 . 1 BCE . 5 FGI . 9 8 JKM . MLJ . 4 FGI . . 2
DCB DEF . 1 8 KJH . 5 HGE . 7 GHI . . 1 BCE . 8 KJH . 5 7 IHF . FGI .
4 FGI . .
""".split()


def prefix(weights):
    return tuple(accumulate(weights, initial=0))


def balance(p, i, k, j):
    # Indices are monotone in either direction.
    assert 0 <= min(i, j) < k < max(i, j) < len(p)
    return 7 * abs(p[k] - p[i]) - 3 * abs(p[j] - p[k])


def plan(vertices):
    """One binary bracketing valid at all vertices at once."""
    sums = [prefix(v) for v in vertices]
    n = len(sums[0]) - 1
    ok = {(i, i + 1): i for i in range(n)}
    for length in range(2, n + 1):
        for i in range(n - length + 1):
            j = i + length
            for k in range(i + 1, j):
                if (i, k) not in ok or (k, j) not in ok:
                    continue
                if all(balance(p, i, k, j) >= 0 and balance(p, j, k, i) >= 0 for p in sums):
                    ok[i, j] = (ok[i, k], ok[k, j])
                    break
    return ok[0, n]


def primitive(v):
    divisor = gcd(*v)
    assert divisor > 0 and min(v) > 0
    return tuple(x // divisor for x in v)


def expand(poly, index, label):
    result = {}
    for v, mask in poly.items():
        assert 0 <= index < len(v)
        w = tuple(10 * x for x in v)
        for bit, a in enumerate((3, 7)):
            split = (a * v[index], (10 - a) * v[index])
            u = primitive(w[:index] + split + w[index + 1:])
            assert u not in result
            result[u] = mask | (label << bit)
    return result


def halves(poly, order, label):
    """Slice both ways through the full-dimensional polytope (sum fixed)."""
    pos, neg, seam = {}, {}, {}
    for v, mask in poly.items():
        d = balance(prefix(v), *order)
        if d == 0:
            seam[v] = mask | label
        else:
            (pos if d > 0 else neg)[v] = d
    assert pos and neg
    n = len(next(iter(poly)))
    # For each facet label, keep the set of its incident vertices as a bitset.
    incident = {}
    for j, mask in enumerate(poly.values()):
        while mask:
            low = mask & -mask
            incident[low] = incident.get(low, 0) | (1 << j)
            mask ^= low
    for v, a in pos.items():
        for w, b in neg.items():
            common = poly[v] & poly[w]
            if common.bit_count() < n - 2:
                continue
            face = (1 << len(poly)) - 1
            labels = common
            while labels:
                low = labels & -labels
                face &= incident[low]
                labels ^= low
            assert face.bit_count() >= 2
            if face.bit_count() != 2:
                continue
            u = primitive(tuple(a * y - b * x for x, y in zip(v, w, strict=True)))
            assert u not in seam and balance(prefix(u), *order) == 0
            seam[u] = common | label
    assert seam
    return tuple({v: poly[v] for v in part} | seam for part in (pos, neg))


def verify():
    tokens = iter(PROOF)
    splits = cuts = leaves = peak = width = depth = 0

    def walk(poly, levels, label):
        nonlocal splits, cuts, leaves, peak, width, depth
        peak = max(peak, len(poly))
        width = max(width, len(levels))
        depth = max(depth, max(levels))
        assert all(len(w) == len(levels) for w in poly)
        t = next(tokens)
        if t == ".":
            leaves += 1
            return t, plan(poly)
        if t.isdecimal():
            splits += 1
            i = int(t)
            children = levels[:i] + (levels[i] + 1,) * 2 + levels[i + 1:]
            return i, walk(expand(poly, i, label), children, label << 2)
        cuts += 1
        order = tuple(ord(c) - ord("A") for c in t)
        lo, hi = halves(poly, order, label)
        return order, walk(lo, levels, label << 1), walk(hi, levels, label << 1)

    # Large on the left. Second/first ranges from 2/5 through 3/7.
    tree = walk({(5, 2): 1, (7, 3): 2}, (0, 0), 4)
    assert next(tokens, None) is None
    print("expansions, cuts, leaves", splits, cuts, leaves)
    print("width, depth, vertices", width, depth, peak)
    assert (splits, cuts, leaves, width, depth) == (44, 45, 46, 13, 5)
    return tree


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    verify()
