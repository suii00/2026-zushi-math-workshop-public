"""Close the six-cycle case of the nine-row induction in LongCycles.md."""
from functools import cache
from itertools import product
from check_long_cycles import (B_FIRST, table, NEG, TABLES, covers, options, retain,
                               schedules, square, wire)


@cache
def step(b, i):
    # Internal B and I. In both directions the I vertex is empty at some time.
    return max(bonus_b + bonus_i + min(wire(((), p, q)), wire((q, p, ())))
               for p, bonus_b in retain(1, b) for q, bonus_i in retain(0, i))


@cache
def constrained(root, a, b, c, f):
    return square(root, (a, b, c, f), gate=True)


def choices(u, group):
    possible = retain(u, group)
    if u % 2 == 0 and group == (B_FIRST, B_FIRST):
        # Two children can be processed when a hole appears here (UC and D).
        possible += (((), -2),)
    if group == (B_FIRST,):
        possible += (((), table(group[0])[3]),)
    return possible


def direct(root, groups):
    best = [NEG] * 5
    for chosen in product(*(choices(i, g) for i, g in enumerate(groups))):
        ports = tuple(i for i, (g, _) in enumerate(chosen) for _ in g)
        if len(ports) > 4:
            continue
        touch = sum(1 << i for i, (g, _) in enumerate(chosen)
                    if i % 2 == 0 and groups[i] and not g)
        bonus = sum(value for _, value in chosen)
        rows = [table(t) for g, _ in chosen for t in g]
        styles = tuple(t[0] for g, _ in chosen for t in g)
        for (word, *indices), value in schedules(6, root, ports, False, touch, styles):
            total = bonus + value + sum(t[j] for t, j in zip(rows, indices))
            best[word] = max(best[word], total)
    return best


def check(root):
    # Test the two directions around the same rooted hexagon. A different
    # decomposition can be chosen for each of the five boundary words.
    short = reflected = remaining = total = 0
    pairs = list(product(options(3), options(4)))
    weakest = min(step(d, e) for d, e in pairs)
    for a, b, c, f in product(options(0), options(1), options(2), options(5)):
        primary = constrained(root, a, b, c, f)
        need = min(max(x - y for x, y in zip(row, primary)) for row in TABLES[root])
        if need <= weakest:
            total += len(pairs)
            continue
        for d, e in pairs:
            total += 1
            first = step(d, e)
            if first >= need:
                continue
            short += 1
            groups = a, b, c, d, e, f
            u, v, w, h, k, z = (groups[(2*root - j) % 6] for j in range(6))
            other = constrained(root, u, v, w, z)
            second = step(h, k)
            combined = [max(x + first, y + second) for x, y in zip(primary, other)]
            if covers(root, combined):
                reflected += 1
                continue
            remaining += 1
            assert covers(root, direct(root, groups)), (root, groups)
    assert total == 22**3 * 11**3 and short == reflected + remaining
    print("IB"[root], total, "short", short, "reflected", reflected, "direct", remaining)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check(0)
    check(1)
