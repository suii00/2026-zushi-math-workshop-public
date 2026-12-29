"""Check arbitrary periodic preferences at bandwidth one, Python 3.12."""
from collections import Counter
from itertools import permutations, product
from math import lcm

# Both sides label an edge by (right index minus left index).
LABELS = (-1, 0, 1)
ORDERS = tuple(permutations(LABELS))


def candidates(n):
    for left in product((*LABELS, None), repeat=n):
        right = [None] * n
        for i, d in enumerate(left):
            if d is None:
                continue
            j = (i + d) % n
            if right[j] is not None:
                break
            right[j] = d
        else:
            yield left, tuple(right)


def stable_pairs(matches, left_rows, right_rows):
    n = len(left_rows)
    for left, right in matches:
        if all(left[i] is not None and left_rows[i].index(left[i]) <= pos or
               right[j] is not None and right_rows[j].index(right[j]) <= right_rows[j].index(d)
               for i, order in enumerate(left_rows) for pos, d in enumerate(order)
               for j in [(i + d) % n]):
            yield left


def test(p):
    lifts = [tuple(candidates(m * p)) for m in (1, 2, 3)]
    counts = Counter()
    for pref in product(ORDERS, repeat=2*p):
        rows, cols = pref[:p], pref[p:]
        base = list(stable_pairs(lifts[0], rows, cols))
        order = {x: tuple(3 if d is None else row.index(d) for d, row in zip(x, rows))
                 for x in base}
        base.sort(key=lambda x: sum(order[x]))
        a = base[0]
        winding = []
        for b in base[1:]:
            if any(x > y for x, y in zip(order[a], order[b])):
                continue
            delta = sum(y - x for x, y in zip(a, b) if x != y)
            assert delta % p == 0
            winding.append(abs(delta // p))
            a = b
        assert a == base[-1] and sum(winding) <= 4
        q = lcm(*winding)
        counts[q] += 1
        for m in (2, 3):
            full = set(stable_pairs(lifts[m-1], rows*m, cols*m))
            repeated = {x * m for x in base}
            assert repeated <= full
            if q == 0:
                assert len(full) >= 2**m and repeated != full
            else:
                assert q in (1, 2)
                assert (repeated != full) == (m == q)
    print(p, sorted(counts.items()))


if __name__ == "__main__":
    for size in (1, 2):
        test(size)
