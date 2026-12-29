"""Capacity.md §4–5. Enumerate balances and replay the two ways around a conflict."""

from collections import Counter
from itertools import combinations_with_replacement, permutations


LABELS = "0123456789a"
EDGES = "01 12 23 34 45 56 47 78 89 7a".split()
WEIGHTS = [4, 3, 5, 5, 2, 9, 2, 0, 9, 9]


def moves():
    graph = {v: set() for v in LABELS}
    for i, j in EDGES:
        graph[i].add(j)
        graph[j].add(i)
    paid = {"D": ("", "0"), "U": ("", "01"), "L": ("1", "0")}
    for j, nbr in graph.items():
        for i, k in permutations(sorted(nbr), 2):
            paid[i + j + k] = (i, j + k)
    return paid


def covers(stock):
    return all(0 <= stock[i] <= 1 for i in LABELS) and all(
        stock[i] or stock[j] for i, j in EDGES
    )


def tight():
    inc = Counter()
    for e, w in zip(EDGES, WEIGHTS, strict=True):
        for i in e:
            inc[i] += w
    assert sum(WEIGHTS) == 48 and inc["0"] == 4
    actions = moves()
    slack = {
        a: 11 + sum(inc[i] for i in take) - sum(inc[i] for i in give)
        for a, (take, give) in actions.items()
    }
    assert min(slack.values()) == 0
    for chosen in combinations_with_replacement(sorted(actions), 5):
        gap = sum(map(slack.__getitem__, chosen))
        for c in range(2):
            if gap + 4 * c > 7:
                continue
            end = Counter({"0": -c})
            for a in chosen:
                take, give = actions[a]
                end.subtract(take)
                end.update(give)
            if covers(end):
                yield chosen + ("C",) * c


def replay(word):
    stock = Counter()
    double = set()
    for a in word:
        if a == "U":
            stock.update("01")
        elif a == "C":
            stock.subtract("0")
        else:
            assert len(a) == 3
            i, j, k = a
            assert len(set(a)) == 3
            assert all(e in EDGES or e[::-1] in EDGES for e in (i + j, j + k))
            stock.subtract(i)
            stock.update((j, k))
        if min(stock.values()) < 0:
            return None
        double.update(i for i in LABELS if stock[i] >= 2)
    assert covers(stock)
    return "".join(sorted(double))


if __name__ == "__main__":
    candidates = list(tight())
    assert len(candidates) == 6
    schedules = {}
    for row in candidates:
        print(" ".join(row))
        for order in permutations(row):
            extra = replay(order)
            if extra is not None:
                schedules[" ".join(order)] = extra
    print(schedules)
    assert schedules == {"U 123 347 745 478": "4", "U 123 347 478 745": "7"}
    assert replay("U 123 347 456 743 478".split()) == ""
