"""Independent square projection and small-board checks for OddArmSweep.md."""
from functools import cache
from itertools import combinations, permutations, product
import sys


def square():
    words = ("", "S", "U", "SR", "UR", "SD", "UD", "URU", "SS",
             "URUR", "SRU", "SU", "US", "SUR", "URD", "URR", "URS")
    # X and Z stand for external neighbours of x and z.
    inside = frozenset("yuv")
    edges = {"".join(sorted(e)) for e in ("Xx", "xy", "yu", "uv", "vz", "zy", "zZ")}

    def adjacent(u, v):
        return "".join(sorted((u, v))) in edges

    paths = []
    for a, b, c in permutations("XxyuvzZ", 3):
        if not (adjacent(a, b) and adjacent(b, c)):
            continue
        if b == "z" and {a, c} == {"y", "v"}:
            continue
        lo = hi = ""
        if b == "x":
            hi = "S" if a == "y" else "R"
        elif "x" in (a, c):
            hi = "U" if c == "x" else "D"
        if b == "z":
            lo = "U" if a == "Z" else "D"
        elif "z" in (a, c):
            lo = "S" if a == "z" else "R"
        paths.append((inside.intersection((a, b)), inside.intersection((c,)), hi, lo))

    queue = [(inside, frozenset(), "", "")]
    seen = set(queue)
    best = {}
    for occ, holes, up, down in queue:
        if holes == inside and up and down:
            for top, bottom in product([None, "y"], [None, "y", "v"]):
                if top and (top not in occ or top == bottom):
                    continue
                if bottom and bottom not in occ:
                    continue
                key = (words.index(up) + len(words)*bool(top),
                       words.index(down) + len(words)*bool(bottom))
                value = 2*bool(bottom) - 2*len(occ)
                best[key] = max(best.get(key, -10), value)
        for deleted, added, hi, lo in paths:
            if not deleted <= occ or added & occ:
                continue
            if up+hi not in words or down+lo not in words:
                continue
            nxt = (occ-deleted | added, holes | deleted, up+hi, down+lo)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    rows = [tuple(map(int, s.split())) for s in sys.stdin]
    assert sorted(rows) == sorted((*key, value) for key, value in best.items())
    print("square", len(seen), len(rows))


def bits(m):
    while m:
        p = m & -m
        yield p
        m -= p


def board(k, fork):
    n = 12 + k
    near = {1 << i: 0 for i in range(n)}
    full = (1 << n)-1

    def link(i, j):
        near[1 << i] |= 1 << j
        near[1 << j] |= 1 << i

    for root in (0, 4, 8):
        for i, j in combinations(range(root, root+4), 2):
            link(i, j)
    link(0, 12)
    for i in range(12, n-1):
        link(i, i+1)
    link(n-1, 4)
    link(4 if fork else 5, 8)

    def connected(m):
        seen = next(bits(m))
        frontier = seen
        while frontier:
            a = frontier & -frontier
            new = near[a] & m & ~seen
            seen |= new
            frontier = (frontier-a) | new
        return seen == m

    @cache
    def alpha(m):
        if not m:
            return 0
        p = next(bits(m))
        return max(alpha(m-p), 1+alpha((m-p) & ~near[p]))

    @cache
    def nu(m):
        if not m:
            return 0
        p = next(bits(m))
        return max([nu(m-p)]+[1+nu(m-p-j) for j in bits(near[p] & m)])

    a, b = alpha(full), nu(full)
    assert n-a-b == 3
    chosen = sum(1 << i for i in (0, 1, 4, 5, 8, 9))
    arm = full ^ ((1 << 12)-1)
    assert nu(chosen) == 3 and connected(chosen | arm)
    assert (alpha(full-chosen), nu(full-chosen)) == (a, n-6-a)
    assert nu(arm) + nu(full-chosen-arm) == n-6-a
    valid = 0
    for group in combinations(near, 6):
        d = sum(group)
        h = full-d
        if (nu(d), nu(h), alpha(h)) != (3, n-6-a, a):
            continue
        valid += 1
        assert not any(connected(d+sum(t)) for t in combinations(bits(h), k-1))

    jumps = sorted({(i+j, z) for j in near for i in bits(near[j]) for z in bits(near[j]-i)})

    @cache
    def solves(m):
        if m.bit_count() == a:
            return not any(near[i] & m for i in bits(m))
        return any(solves(m-p+q) for p, q in jumps if m & (p+q) == p)

    assert any(solves(full-i) for i in near)
    print(k, "fork" if fork else "path", n, a, b, valid, a, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    square()
    for length in (5, 7):
        for branch in (False, True):
            board(length, branch)
