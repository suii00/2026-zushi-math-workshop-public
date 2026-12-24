"""Finite local certificates for Linear.md, independent of the values below each child."""
from itertools import combinations_with_replacement, product
from functools import cache


@cache
def plans(types, start, final):
    # Only the unpaired children of a group appear here.
    # E has the two children used to open and close that group.
    group = tuple(j for j, kind in enumerate(types) for _ in range(
        2 if kind == "E" else 0 if kind == "C" else 1))
    active = tuple(i for i, j in enumerate(group) if types[j] != "B")
    # Root v = 0, intermediates 1..d, children at d+1+i.
    d = len(types)
    first = d+1
    full = (1 << (first+len(group))) - 1
    results = {}

    def search(live, normal, donor, opened, value):
        # A child counted as normal is never touched again.
        # A donor may receive a peg once, or be matched to its intermediate.
        def at(j):
            return (live >> j) & 1

        if all(opened >> j & 1 or t in "BC" for j,t in enumerate(types)) and all(
                (normal | donor) >> i & 1 for i in active):
            if (final and start == 0) or not at(0):
                pairs = {j for i, j in enumerate(group) if (donor >> i) & 1
                         and not at(first+i) and at(j+1)}
                if final and start == 0 and not at(0):
                    if any(at(j+1) and j not in pairs for j in range(d)):
                        pairs.add(-1)
                mask = tuple((normal >> i) & 1 for i in active)
                results[mask] = max(results.get(mask, -100), value + len(pairs))

        for i, j in enumerate(group):
            x, child = j+1, first+i
            if not ((normal | donor) >> i & 1):
                if at(child) and at(x) and not at(0):
                    search(live ^ (1 << child | 1 << x | 1), normal | (1 << i),
                           donor, opened | (1 << j), value+1)
                if at(child) and at(x) and i in active:
                    for k, y in enumerate(group):
                        if j == y and donor >> k & 1 and not at(first+k):
                            search(live ^ (1 << child | 1 << x | 1 << (first+k)),
                                   normal | (1 << i), donor, opened | (1 << j), value+1)
                if at(child) and not at(x) and i in active:
                    search(live ^ (1 << child | 1 << x), normal, donor | (1 << i),
                           opened, value-1)
            if at(0) and at(x) and not at(child) and (
                    donor >> i & 1 or types[j] == "B"):
                search(live ^ (1 << child | 1 << x | 1), normal, donor,
                       opened | (1 << j), value+1)

        if at(0):
            for j, k in product(range(d), repeat=2):
                if at(j+1) and not at(k+1):
                    search(live ^ (1 << (j+1) | 1 << (k+1) | 1), normal, donor,
                           opened | (1 << j), value-1)

    if start == 0:
        search(full ^ 1, 0, 0, 0, 0)
    else:
        for j in range(d):
            search(full ^ (1 | 1 << (j+1)), 0, 0, 1 << j, 0)
    return results


def check(types, final):
    ordinary = plans(types, 0, final)
    for start in range(1+int(final)):
        other = plans(types, start, final)
        # Every child is used twice and at least once in ordinary mode.
        assert any(x+y >= (len(types)+1)//2 and all(a or b for a,b in zip(s,t,strict=True))
                   for s,x in ordinary.items() for t,y in other.items()), (types, final, start)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    count = 0
    for final in (False, True):
        check("E", final)
        count += 1
        for d in (range(1,4) if final else [3]):
            for types in combinations_with_replacement("ABC" if final else "AB", d):
                if types.count("C") <= 1:
                    check(types, final)
                    count += 1
    print("group patterns", count)
