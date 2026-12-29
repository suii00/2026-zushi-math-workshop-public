"""Count.md の射影個数を合法手順の直接探索と照合する。Python 3.12。"""

from functools import cache
from itertools import combinations_with_replacement, product
from random import Random

from count import count


def enumerate_legal(cap, actions, bounds):
    """指定手の残数と追加手の使用数を持ち、合法な一手を全て試す。"""
    n = len(cap)
    answer = set()

    @cache
    def visit(x, current, todo, extra):
        if not any(todo):
            values = tuple((x[i], current[i], extra[2*i], extra[2*i+1]) for i in range(n))
            if all(a <= value <= b for row, limits in zip(values, bounds)
                   for value, (a, b) in zip(row, limits)):
                answer.add(values)
        for j, (p, out, _) in enumerate(actions):
            if not todo[j] or (p is not None and not current[p]):
                continue
            y = tuple(v + z - (i == p) for i, (v, z) in enumerate(zip(current, out)))
            if all(v <= b for v, b in zip(y, cap)):
                visit(x, y, todo[:j] + (todo[j] - 1,) + todo[j+1:], extra)
        for j, used in enumerate(extra):
            i, remove = divmod(j, 2)
            if used == bounds[i][2+remove][1]:
                continue
            value = current[i] + (1 if not remove else -1)
            if 0 <= value <= cap[i]:
                y = current[:i] + (value,) + current[i+1:]
                visit(x, y, todo, extra[:j] + (used + 1,) + extra[j+1:])

    for x in product(*(range(row[0][0], row[0][1] + 1) for row in bounds)):
        visit(x, x, tuple(m for _, _, m in actions), (0,) * (2*n))
    visit.cache_clear()
    return answer

def compare(cap, actions, bounds, projections):
    legal = enumerate_legal(cap, actions, bounds)
    sizes = []
    for masks in projections:
        coordinates = [(v, i) for v, mask in enumerate(masks)
                       for i in range(4) if mask >> i & 1]
        expected = len({tuple(row[v][i] for v, i in coordinates) for row in legal})
        actual = count(cap, actions, bounds, masks)
        assert actual == expected, (cap, actions, bounds, masks, actual, expected)
        sizes.append(actual)
    return len(sizes), sum(sizes), len(legal)


def all_small():
    cap = (1, 1)
    bounds = [((0, 1),) * 4] * 2
    options = [(p, z, 1) for p in (None, 0, 1) for z in product(range(2), repeat=2)
               if (any(z) if p is None else not z[p])]
    results = [compare(cap, a, bounds, product(range(16), repeat=2))
               for k in range(4) for a in combinations_with_replacement(options, k)]
    print("all", len(results), *(sum(z) for z in zip(*results)))


def crossing():
    actions = [(0, (0, 1, 1), 1), (2, (1, 1, 0), 1),
               (1, (1, 0, 0), 1), (1, (0, 0, 1), 1)]
    bounds = [((0, 1),) * 4] * 3
    print("crossing", *compare((1, 1, 1), actions, bounds, product(range(16), repeat=3)))


def sample():
    rng = Random(132032)

    def interval(k):
        return tuple(sorted((rng.randrange(k+1), rng.randrange(k+1))))

    results = []
    for _ in range(300):
        n = rng.randrange(1, 5)
        cap = [rng.randrange(1, 4) for _ in range(n)]
        bounds = [(interval(b), interval(b), interval(2), interval(2)) for b in cap]
        actions = []
        for _ in range(rng.randrange(5)):
            p = rng.choice([None, *range(n)])
            out = tuple(0 if i == p else rng.randrange(b+1) for i, b in enumerate(cap))
            actions.append((p, out, rng.choice((1, 1, 2))))
        masks = [[i] * n for i in (0, 2, 3, 15)]
        masks.extend([rng.randrange(16) for _ in range(n)] for _ in range(16))
        results.append(compare(cap, actions, bounds, masks))
    print("sample", len(results), *(sum(z) for z in zip(*results)))

def large():
    k = 10**100
    ranges = [((0, k), (0, k), (0, 0), (0, 0))] * 2
    swap = [(0, (0, 1), k), (1, (1, 0), k)]
    assert count((k, k), swap, ranges, (2, 2)) == (k + 1)**2 - 2
    all_four = count((k,), [], [((0, k),) * 4], (15,))
    assert all_four == (k + 1)**2 + k * (k + 1) * (2*k + 1) // 3
    print("large", len(str(all_four)))


if __name__ == "__main__":
    all_small()
    crossing()
    sample()
    large()
