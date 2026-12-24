"""Selective application of two omissions for TreeWords.md."""
from functools import lru_cache

from supply13_omit import (
    child_lists, counts, fib, finish, orders, root_type, works,
)


def candidates(children, types, guaranteed):
    """Additional words for two omissions in different or equal children."""
    for order in orders(children):
        words = [{""}, set(), set(), set(), set(), set()]
        for m, i in order:
            child = [*types[m][i][1:], *guaranteed(m, i)]
            updated = [set() for _ in range(6)]
            for r, a in enumerate(words):
                for s, b in enumerate(child):
                    if not (r & s & 1) and r + s < 6:
                        updated[r + s].update(x + y for x in a for y in b)
            words = updated
        yield words


def run():
    if not __debug__:
        raise RuntimeError("Run without -O")
    types, forms = {}, {}

    def extra(children, z):
        a, b = set(), set()
        for words in candidates(children, types, guaranteed):
            x, y = finish(z, words[4], words[5])
            a.update(x)
            b.update(y)
            if z:
                x, y = finish(0, words[2], words[3])
                a.update(x)
                b.update(y)
        return a, b

    @lru_cache(None)
    def guaranteed(m, i):
        """For a merged type use only words shared by all its representations."""
        z = types[m][i][0]
        opts = [extra(children, z) for children in forms[m][i]]
        return tuple(set.intersection(*s) for s in zip(*opts))

    for n in range(1, 15):
        seen = {}
        total = checked_twice = 0
        for children in child_lists(n - 1, types):
            for z in (0, 1):
                if not z and not children:
                    continue
                if z and any(types[m][i][0] for m, i in children):
                    continue
                root = root_type(children, z, types)
                total += 1
                if n <= 10:
                    full = root[1] | root[3]
                    assert any(len(w) <= n
                               and (n > 8 or 5 * len(w) <= 4 * n)
                               and (n > 7 or (3 * len(w) <= 2 * n
                                              and len(w) + counts(w)[0] <= n))
                               for w in full)
                if n >= 13:
                    pair = fib(n - 9) + z
                    length = fib(n - 8) + 1
                    if works(root, n, pair, length):
                        continue
                if n == 14:
                    checked_twice += 1
                    a, b = extra(children, z)
                    assert works((z, a, b, set(), set()), n, pair, length)
                else:
                    seen.setdefault(root, []).append(children)
        types[n] = list(seen)
        forms[n] = list(seen.values())
        print(f"n={n:2d} inputs={total:6d} retained={len(seen):5d} "
              f"second checks={checked_twice}")


if __name__ == "__main__":
    run()
