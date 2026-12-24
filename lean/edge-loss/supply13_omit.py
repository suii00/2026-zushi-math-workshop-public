"""Base cases for the one-peg relaxation of TreeWords.md."""

from supply13_exact_words import child_lists, counts, fib, lift, orders, stable_variants


def combine(left, right):
    """Indices record two bits. 1 = initial hole, 2 = omitted peg."""
    out = [set() for _ in range(4)]
    for i, first in enumerate(left):
        for j, second in enumerate(right):
            if not i & j:
                out[i | j].update(a + b for a in first for b in second)
    return out


def finish(target, full, hole):
    no_hole = {lift(w, target, False) for w in full}
    one_hole = {lift(w, target, True) for w in full}
    one_hole.update(lift(w, target, False) for w in hole)
    if "" in one_hole:
        one_hole.add("SFRF" if target else "FE")
    for w in ("F", "S", "SS"):
        if w in one_hole:
            one_hole.add(w + ("EF" if target else "FE"))
    return no_hole, one_hole


def root_type(children, target, types):
    out = [set() for _ in range(4)]
    for order in orders(children):
        words = [{""}, set(), set(), set()]
        for m, j in order:
            words = combine(words, types[m][j][1:])
        # Keep the original target at the root.
        for i in (0, 2):
            a, b = finish(target, words[i], words[i + 1])
            out[i].update(a)
            out[i + 1].update(b)
        # The one omission can instead be at the root, including a leaf.
        if target:
            a, b = finish(0, words[0], words[1])
            out[2].update(a)
            out[3].update(b)
    return (target, *map(frozenset, out))


def works(root, n, pair_limit, length_limit):
    def matches(w):
        return (len(w) <= length_limit and counts(w)[0] <= pair_limit
                and w.count("E") + w.count("R") <= n)

    _, full, hole, full_drop, hole_drop = root
    return (any(map(matches, full)) or any(map(matches, full_drop))
            or any(map(matches, stable_variants(hole)))
            or any(map(matches, stable_variants(hole_drop))))


def check_small(n, root):
    def no_hole(w):
        total = len(w)
        next_total = total + counts(w)[0]
        return (w.count("E") + w.count("R") <= n
                and (n > 4 or (3 * total <= 2 * n and next_total <= n))
                and (n > 6 or (5 * total <= 4 * n and 5 * next_total <= 6 * n))
                and (n > 7 or (total <= n and 5 * next_total <= 8 * n and 5 * counts(w)[0] <= 3 * n))
                and (n > 8 or (total <= 2 * n and next_total <= 3 * n and counts(w)[0] <= n))
                and total <= 5 * n and next_total <= 8 * n and counts(w)[0] <= 3 * n)

    def best(w):
        return (3 * len(w) <= 2 * n and len(w) + counts(w)[0] <= n
                and 5 * counts(w)[0] <= 3 * n)

    _, a, b, c, d = root
    assert any(map(no_hole, a))
    assert (any(map(best, a)) or any(map(best, c))
            or any(map(best, stable_variants(b)))
            or any(map(best, stable_variants(d))))


def roots(n, types):
    for children in child_lists(n - 1, types):
        for target in (0, 1):
            if not children and not target:
                continue
            if target and any(types[m][i][0] for m, i in children):
                continue
            yield root_type(children, target, types)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    types = {}
    for n in range(1, 13):
        types[n] = list(set(roots(n, types)))
        for root in types[n]:
            check_small(n, root)
        print(f"n={n:2d} types={len(types[n]):5d}")

    count = 0
    for root in roots(13, types):
        assert works(root, 13, fib(5) + root[0], fib(6) + 1)
        count += 1
    print(f"n=13 inputs={count}")


if __name__ == "__main__":
    main()
