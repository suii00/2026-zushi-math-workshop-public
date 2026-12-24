"""Enumerate right residuals for all inputs encoding three 10-bit heaps."""

from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-1/04-09-11-12"))
from pass_masks import completions, masks


@lru_cache(None)
def losing(heaps, can_pass):
    if not any(heaps):
        return True
    if can_pass and losing(heaps, False):
        return False
    for j, pile in enumerate(heaps):
        for smaller in range(pile):
            child = heaps[:j] + (smaller,) + heaps[j + 1:]
            if losing(tuple(sorted(child)), can_pass):
                return False
    return True


def full_cube(table, width):
    """All suffix bits unspecified by the P triple list are zero."""
    last = len(table)
    seen = {}
    for a, row in enumerate(table):
        high_a, i = divmod(a, width)
        for b, c in enumerate(row):
            if c >= last:
                continue
            high_b, j = divmod(b, width)
            high_c, k = divmod(c, width)
            key = (high_a, high_b, high_c)
            seen[key] = seen.get(key, 0) | (1 << ((i * width + j) * width + k))
    assert len(seen) < (last // width) ** 3
    return seen


def permute_mask(mask, order):
    result = 0
    while mask:
        bit = mask & -mask
        index = bit.bit_length() - 1
        triple = index // 16, (index // 4) % 4, index % 4
        i, j, k = (triple[t] for t in order)
        result |= 1 << (16 * i + 4 * j + k)
        mask ^= bit
    return result


def independent_masks(side, width):
    """Visit sorted triples by (largest, middle, smallest), without a mex table."""
    partners = [0] * side
    found = {}
    for c in range(side):
        for b in range(c + 1):
            if partners[b] & (1 << c):
                continue
            forbidden = partners[b] | partners[c] | (1 << (b ^ c))
            available = ((1 << (b + 1)) - 1) & ~forbidden
            if b == c == 0:
                a = 0
            elif available:
                a = (available & -available).bit_length() - 1
            else:
                continue
            # All three unordered pairs now have their unique losing completion.
            for u, v in ((a, b), (a, c), (b, c)):
                partners[u] |= 1 << v
                partners[v] |= 1 << u
            for x, y, z in set(permutations((a, b, c))):
                key = x // width, y // width, z // width
                bit = ((x % width) * width + y % width) * width + z % width
                found[key] = found.get(key, 0) | (1 << bit)
    return found


def main():
    table = completions(1024)
    for a, b, c in product(range(16), repeat=3):
        assert (table[a][b] == c) == losing(tuple(sorted((a, b, c))), True)
    for a, row in enumerate(table):
        for b, c in enumerate(row):
            if c < 1024:
                assert table[b][c] == a and table[c][a] == b

    small = [row[:512] for row in table[:512]]
    old = masks(small, True)
    assert (len(old), len(set(old.values()))) == (34038, 14172)
    ordered = set(masks(small, False).values())
    symmetric = {permute_mask(v, p) for v in ordered for p in permutations(range(3))}
    print("published / ordered / permuted nonempty", len(set(old.values())), len(ordered),
          len(symmetric))
    short_masks = []
    for width in (1, 2):
        side = 256 * width
        mask = full_cube([row[:side] for row in table[:side]], width)
        assert independent_masks(side, width) == mask
        short_masks.append(mask)
    for width in (2, 4, 8, 16):
        whole = full_cube(table, width)
        if width == 4:
            assert independent_masks(1024, width) == whole
            short_masks.append(whole)
            # The two small coordinates can occur in any order.
            from_cube = {v for prefix, v in whole.items() if sorted(prefix)[1] < 128}
            assert symmetric == from_cube and (0, 0, 255) not in whole
        print("suffix bits, nonempty prefixes, distinct masks incl. empty",
              width.bit_length() - 1, len(whole), len(set(whole.values())) + 1)

    keys = set().union(*(m.keys() for m in short_masks))
    assert len(keys) == 275538 and (0, 0, 255) not in keys
    left, right = (0, 2, 3), (0, 3, 4)
    assert (left not in short_masks[0]) and (right in short_masks[0])
    assert all(mask.get(left, 0) == mask.get(right, 0) for mask in short_masks[1:])
    print("prefixes accepting at least one of 73 continuations", len(keys))
    for lengths, expected in (((2,), 73024), ((1, 2), 102221),
                              ((0, 2), 79950), ((0, 1, 2), 107644)):
        observed = {tuple(short_masks[t].get(prefix, 0) for t in lengths) for prefix in keys}
        observed.add((0,) * len(lengths))
        assert len(observed) == expected
        print("suffix lengths, number of distinct signatures", lengths, len(observed))


if __name__ == "__main__":
    main()
