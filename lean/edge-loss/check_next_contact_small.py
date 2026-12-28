"""Exterior costs and uncut games for NextContact.md."""
from collections import Counter
from itertools import combinations
from pathlib import Path

from check_move_to_leaf import numbers
from check_rank_four_all_small import examples
from check_rank_three_small import canonical
from check_twin_entrance_small import compare, prices


def costs():
    def clear(state, vacant):
        return None if "c" in state else 0

    def charge(state, vacant):
        return (1+("y" in state)) if "c" in state else 0

    source = Path(__file__).with_name("check_next_contact.cpp").read_text()
    for key, links, extra, fee in [
            ("bare", "xp py yz yw wb zc", 3, clear),
            ("star", "xp py yz yw wb zc pr ps", 5, clear),
            ("leaves", "xp py yz yw wh hb zc", 4, charge)]:
        compare(source, key, prices(links.split(), extra, fee))


def independent(n, edges):
    return [s for s in range(1 << n) if all(not (s >> i & s >> j & 1) for i, j in edges)]


def play(n, edges, alpha, y):
    for leaves in range(3):
        x = n+1
        g = edges+[(y, n), (n, x)]+[(n, x+i+1) for i in range(leaves)]
        a, m, d = numbers(x+1+leaves, g, x)
        assert a == alpha+1+leaves and m+a == d+x+1+leaves and 5*d <= x+1+leaves


def full():
    seen, counts = set(), Counter()
    for n, edges in examples(7):
        for edge in combinations(range(n), 2):
            if edge in edges or edge[::-1] in edges:
                continue
            g = edges+[edge]
            key = n, canonical(n, g)
            if key in seen:
                continue
            seen.add(key)
            good = independent(n, g)
            alpha = max(s.bit_count() for s in good)
            for y in range(n):
                if sum(y in a for a in g) != 2:
                    continue
                if any(not (s >> y & 1) for s in good if s.bit_count() == alpha):
                    continue
                play(n, g, alpha, y)
                counts[n] += 3
    print("degree two", sorted(counts.items()))


def contacts():
    counts = Counter()
    for n, edges in examples(7):
        if n > 6 and counts[7] >= 12:
            break
        good = independent(n, edges)
        alpha = max(s.bit_count() for s in good)
        for b, c in combinations(range(n), 2):
            mask = (1 << b) | (1 << c)
            if max(s.bit_count() for s in good if not s & mask) != alpha-2:
                continue
            w, y, z = range(n, n+3)
            g = edges+[(b, w), (w, y), (y, z), (z, c)]
            play(n+3, g, alpha+1, y)
            counts[n] += 3
    print("two contacts", sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    costs()
    full()
    contacts()
