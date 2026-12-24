"""Finite part of TreeWords.md, using only the Python standard library."""

from itertools import product


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def counts(word):
    pairs = word.count("F") + word.count("E")
    return pairs, len(word) - pairs


def lift(word, target, hole):
    """Run all child requests. Emit the requests of their parent."""
    occupied = not hole
    out = []
    for request in word:
        if request == "R":
            if occupied:
                out.append("E")
            occupied = True
        else:
            if not occupied:
                out.append("F")
            if request == "F":
                out.append("S")
            elif request == "E":
                out.append("R")
            else:
                assert request == "S"
            occupied = False
    if occupied != target:
        out.append("E" if occupied else "F")
    return "".join(out)


def child_lists(total, types, largest=None):
    """Nonincreasing multisets of earlier types. The size is the first key."""
    if not total:
        yield ()
        return
    for n in range(1, min(total, largest[0] if largest else total) + 1):
        for index in range(len(types[n])):
            key = n, index
            if largest and key > largest:
                break
            for tail in child_lists(total - n, types, key):
                yield (key,) + tail


def orders(children):
    """All distinct permutations of a sorted multiset."""
    if not children:
        yield ()
    for i, key in enumerate(children):
        if i and key == children[i - 1]:
            continue
        for tail in orders(children[:i] + children[i + 1:]):
            yield (key,) + tail


def root_type(children, target, types):
    no_hole, one_hole = set(), set()
    for order in orders(children):
        zero, one = {""}, set()
        for n, index in order:
            _, u, v = types[n][index]
            one = {a + b for a, b in product(one, u)} | {
                a + b for a, b in product(zero, v)
            }
            zero = {a + b for a, b in product(zero, u)}
        no_hole.update(lift(w, target, False) for w in zero)
        one_hole.update(lift(w, target, True) for w in zero)
        one_hole.update(lift(w, target, False) for w in one)

    # Optional operations restoring the specified occupancy of the root.
    if "" in one_hole:
        assert not target or children
        one_hole.add("SFRF" if target else "FE")
    for w in ["F", "S", "SS"]:
        if w in one_hole:
            one_hole.add(w + ("EF" if target else "FE"))
    return target, frozenset(no_hole), frozenset(one_hole)


def stable_variants(one_hole):
    for w in one_hole:
        if w[:2] in ("FS", "SF", "FF", "FE"):
            yield w
        if w and w[0] in "FS":
            yield w[0] + ("EF" if w[0] == "F" else "FE") + w[1:]


def check(n, root):
    z, no_hole, one_hole = root
    def full_ok(w):
        pairs, singles = counts(w)
        if pairs > fib(n) or singles > fib(n - 1):
            return False
        if n <= 11 and (pairs > 2 * n or 2 * len(w) > 7 * n):
            return False
        if n <= 7 and (5 * pairs > 3 * n or len(w) > n):
            return False
        return w.count("E") + w.count("R") <= n

    assert any(full_ok(w) for w in no_hole)
    if n < 8:
        return False
    allowed = no_hole | frozenset(stable_variants(one_hole))
    if n < 12:
        assert any(5 * counts(w)[0] <= 3 * n and len(w) <= n for w in allowed)
        return False
    assert n == 12
    cap = fib(n - 6) + z, fib(n - 7) + 1 - z
    good = {counts(w) for w in allowed
            if w.count("E") + w.count("R") <= n
            and all(a <= b for a, b in zip(counts(w), cap))}
    assert good
    return good == {cap}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    types = {}
    for n in range(1, 13):
        roots = set()
        for children in child_lists(n - 1, types):
            for target in (0, 1):
                if not target and not children:
                    continue
                if target and any(types[m][j][0] for m, j in children):
                    continue
                roots.add(root_type(children, target, types))
        types[n] = list(roots)
        equal = sum(check(n, root) for root in roots)
        print(f"n={n:2d} types={len(roots):5d}")
    assert equal > 0
    print(f"both bounds attained at n=12: {equal} types")


if __name__ == "__main__":
    main()
