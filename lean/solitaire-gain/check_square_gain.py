"""Verify the five local replacements, then an obstruction to a stronger rule."""

from check_atlas import compute
from check_example import jumps, successors


def play(edges, start, moves):
    legal = jumps(edges)
    p = start
    for a, b, c in moves:
        assert (a, b, c) in legal and a in p and b in p and c not in p
        p = p ^ {a, b, c}
    return p


def local():
    x, a, b, y, u = range(5)
    h = [(x, a), (a, b), (b, y), (a, u)]
    g = h + [(x, y)]
    rows = [
        ({a, b}, (b, a, x), x, (a, x, y), (b, y, x)),
        ({a, b}, (b, a, u), y, (b, y, x), (x, a, u)),
        ({a, b, u}, (u, a, x), y, (b, y, x), (u, a, b)),
        ({a, u}, (u, a, b), y, (u, a, x), (x, y, b)),
        ({a, u}, (u, a, x), y, (u, a, b), (b, y, x)),
    ]
    for p, step, extra, first, second in rows:
        assert not (p & {x, y})
        assert play(h, p, [step]) == play(g, p | {extra}, [first, second])
    print("replacements", len(rows))


def branches():
    # Each singleton v denotes the entire prefix within the branch at v.
    x, a, b, y, u = range(5)
    skeleton = [(x, a), (a, b), (b, y)]
    rows = [
        ((b, a, x), x, [a, b, (a, x, y), x, (b, y, x), y]),
        ((b, a, u), y, [a, b, (b, y, x), (x, a, u), x, y]),
        ((u, a, x), y, [a, b, x, (b, y, x), (u, a, b), y]),
        ((u, a, b), y, [a, b, (u, a, x), (x, y, b), x, y]),
        ((u, a, x), y, [a, b, x, (u, a, b), (b, y, x), y]),
        ((x, a, b), x, [a, b, (a, x, y), x, (x, y, b), y]),
        ((x, a, u), y, [a, x, (b, a, u), (x, y, b), b, y]),
        ((a, x, u), x, [a, (a, x, y), x, (y, x, u), b, y]),
    ]
    tested = 0
    for i, (step, extra, schedule) in enumerate(rows):
        origin, middle, landing = step
        h = skeleton + ([(middle, u)] if u in step else [])
        for mask in range(1 << 5):
            end = {v for v in range(5) if mask & (1 << v)}
            if u in end and u not in step:
                continue
            if not {origin, middle} <= end or landing in end:
                continue
            if step == (u, a, x) and (b in end) != (i == 2):
                continue
            p = {a, b, extra}
            done = set()
            for item in schedule:
                if isinstance(item, int):
                    assert item not in done and (item in p) == (item in {a, b})
                    done.add(item)
                    changed = {item, u} if item == middle and u in step else {item}
                    p = (p - changed) | (end & changed)
                else:
                    assert u not in item or middle in done
                    p = play(h + [(x, y)], p, [item])
            assert done == {a, b, x, y} and p == play(h, end, [step])
            tested += 1
    print("branch schedules", len(rows), "boundary cases", tested)


def obstruction():
    h = [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (3, 6), (6, 7),
         (1, 8), (8, 9), (1, 10), (2, 11), (5, 12), (7, 13)]
    g = h + [(0, 3)]
    cover = frozenset({1, 2, 4, 5, 6, 7, 8})
    steps = [(5, 4, 0), (7, 6, 3), (1, 8, 9), (3, 2, 1), (0, 1, 8), (9, 8, 1)]
    assert all(a in cover or b in cover for a, b in h)
    assert play(h, cover, steps) == {1}
    paths = jumps(g)
    earliest = []
    for extra in (0, 3):
        reached = successors(paths, cover | {extra})
        for length in range(1, len(steps)+1):
            reached = {t for s in reached for t in successors(paths, s)}
            if play(h, cover, steps[:length]) in reached:
                earliest.append(length)
                break
    assert earliest == [6, 4]
    assert max(compute(14, h)[0]) == max(compute(14, g)[0]) == 7
    print("first agreement", earliest, "F(G) = F(H) = 7")


if __name__ == "__main__":
    local()
    branches()
    obstruction()
