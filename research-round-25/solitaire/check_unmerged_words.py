"""Cross-check TreeWords.md without identifying trees by their word sets.

Run with python3.12 -B check_unmerged_words.py. Standard library only.
Enumerate unlabelled rooted trees with a distinguished independent target
containing all childless vertices. Different trees or targets stay distinct
up to rooted isomorphism, even when they realize the same pair of languages.
Check the stated budgets for every object before counting language types.
"""

from functools import cache


LIMIT = 12
# For a child request, (output at an empty parent, output at a full parent,
# parent state afterwards). Only R leaves the parent occupied.
TRANSITIONS = {
    "F": ("FS", "S", 0),
    "S": ("F", "", 0),
    "E": ("FR", "R", 0),
    "R": ("", "E", 1),
}
FIB = [0, 1]
for _ in range(2, LIMIT + 1):
    FIB.append(FIB[-1] + FIB[-2])


@cache
def emit(word, occupied, target):
    parts = []
    for request in word:
        step = TRANSITIONS[request]
        parts.append(step[occupied])
        occupied = step[2]
    if occupied != target:
        parts.append("F" if target else "E")
    return "".join(parts)


def check_budgets(n, target, full, hole):
    """Check simultaneous inequalities. Return whether both caps are tight."""
    def costs(word):
        pairs = word.count("E") + word.count("F")
        return pairs, len(word) - pairs, word.count("E") + word.count("R")

    def full_bounds(a, b, reverse):
        if a > FIB[n] or b > FIB[n - 1] or reverse > n:
            return False
        if n <= 11 and (a > 2 * n or 2 * (a + b) > 7 * n):
            return False
        return n > 7 or (5 * a <= 3 * n and a + b <= n)

    assert any(full_bounds(*costs(w)) for w in full)
    if n == 1:
        assert full == {""} and target == 1
    if n < 8:
        return False

    # Insertions after the first letter are confined to this top-level test.
    allowed = set(full)
    for w in hole:
        if w.startswith(("FS", "SF", "FF", "FE")):
            allowed.add(w)
        if w.startswith("F"):
            allowed.add("FEF" + w[1:])
        if w.startswith("S"):
            allowed.add("SFE" + w[1:])
    if n < LIMIT:
        assert any(5 * a <= 3 * n and a + b <= n for a, b, _ in map(costs, allowed))
        return False

    cap_a, cap_b = FIB[n - 6] + target, FIB[n - 7] + 1 - target
    lengths = [a + b for a, b, r in map(costs, allowed)
               if a <= cap_a and b <= cap_b and r <= n]
    assert lengths
    # Equality here forces both inequalities to be tight for every witness.
    return min(lengths) == cap_a + cap_b


def main():
    # A tree has its own numerical ID, equal to its position in data.
    # Only the two language sets and target are needed when using this ID.
    data = []
    forests = [[] for _ in range(LIMIT)]
    forests[0].append(())

    @cache
    def words(ids):
        """Remove one first child and distribute at most one initial hole."""
        if not ids:
            return {""}, set()
        result = set(), set()
        for first in set(ids):
            pos = ids.index(first)
            rest = words(ids[:pos] + ids[pos + 1:])
            child = data[first]
            for h in (0, 1):
                for k in range(2 - h):
                    result[h + k].update(u + v for u in child[1 + h] for v in rest[k])
        return result

    for n in range(1, LIMIT + 1):
        start = len(data)
        tight = set()
        tight_count = 0
        assert len(set(forests[n - 1])) == len(forests[n - 1])
        for children in forests[n - 1]:
            zero, one = words(children)
            for z in (0, 1):
                if z == 0 and not children:
                    continue
                if z == 1 and any(data[i][0] for i in children):
                    continue
                full = frozenset(emit(w, 1, z) for w in zero)
                hole = {emit(w, 0, z) for w in zero} | {emit(w, 1, z) for w in one}
                if "" in hole:
                    assert not z or children
                    hole.add("SFRF" if z else "FE")
                for w in hole.intersection(("F", "S", "SS")):
                    hole.add(w + ("EF" if z else "FE"))
                obj = z, full, frozenset(hole)
                if check_budgets(n, *obj):
                    tight_count += 1
                    tight.add(obj)

                # Adjoin this new largest ID to every forest that fits.
                # Increasing weights permit arbitrary repetitions of the ID.
                # Removing the largest ID recovers the unique predecessor.
                index = len(data)
                data.append(obj)
                for j in range(LIMIT - n):
                    forests[j + n].extend(old + (index,) for old in forests[j])

        count = len(data) - start
        types = len(set(data[start:]))
        print(f"n={n:2d} trees_with_target={count:5d} types={types:5d}")
    print(f"both caps forced at n={LIMIT}: {tight_count} trees, {len(tight)} types")
    assert (count, types, tight_count, len(tight)) == (34382, 16888, 3, 3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()
