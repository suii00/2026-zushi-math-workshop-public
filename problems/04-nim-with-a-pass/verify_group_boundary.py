"""Finite certificates for the group-representation boundaries in notes.md."""

from functools import cache


# Row, starting column, and the eight completion values relative to that column.
BLOCKS = (
    (1, (1, 0, 3, 2, 5, 4, 7, 6)),
    (3, (0, 1, 2, 3, 4, 5, 6, 7)),
    (9, (3, 2, 1, 0, 7, 6, 5, 4)),
    (10, (2, 3, 0, 1, 6, 7, 4, 5)),
    (10, (3, 4, 5, 0, 1, 2, 7, 6)),
)


def compute_rows(last_column):
    rows = []
    for a in range(len(BLOCKS)):
        row, used = [], set()
        first_unused = 0
        for b in range(last_column + 1):
            forbidden = {previous[b] for previous in rows}
            if a or b:
                forbidden.add(a ^ b)
            c = first_unused
            while c in forbidden or c in used:
                c += 1
            row.append(c)
            used.add(c)
            while first_unused in used:
                first_unused += 1
        rows.append(row)
    return rows


@cache
def losing(heaps, pass_available):
    """Evaluate all legal types of move recursively, including the shared pass."""
    if not any(heaps):
        return True
    if pass_available and losing(heaps, False):
        return False
    for i, size in enumerate(heaps):
        for smaller in range(size):
            child = tuple(sorted((*heaps[:i], smaller, *heaps[i + 1:])))
            if losing(child, pass_available):
                return False
    return True


def label(b):
    k, residue = divmod(b - 1, 4)
    q = 2 * k
    return ((q, q), (q + 1, q), (-q - 1, q + 1), (-q, q + 1))[residue]


def product(left, right):
    p, q = left
    u, v = right
    return (p - u if q % 2 else p + u, q + v)


def check_row_certificates(rows):
    for row, (start, block) in zip(rows, BLOCKS):
        assert set(row[:start]) == set(range(start))
        assert tuple(x - start for x in row[start:start + 8]) == block
        assert set(block) == set(range(8))
        for b in range(start, len(row)):
            blocks, offset = divmod(b - start, 8)
            assert row[b] == start + 8 * blocks + block[offset]


def check_sorted_models(rows, last_column):
    multipliers = ((1, 0), (0, 0), (0, 1), (1, 1))
    # The extra output columns include every completion within the tested range.
    inverse = {label(c): c for c in range(13, last_column + 9)}
    assert len(inverse) == last_column - 4
    for b in range(13, last_column + 1):
        for a, xor_mask in enumerate((1, 0, 3)):
            assert 1 + ((b - 1) ^ xor_mask) == rows[a][b]
        for a, multiplier in enumerate(multipliers):
            predicted = inverse.get(product(multiplier, label(b)))
            expected = rows[a][b]
            assert (predicted if predicted is not None and predicted >= b else None) == (
                expected if expected >= b else None
            )


def check_obstructions(rows, last_column):
    for t in range(12, last_column - 5, 4):
        positives = [(1, t + i, t + i) for i in (2, 3, 4)]
        positives += [(2, t + 2, t + 3), (3, t + 3, t + 5), (3, t + 2, t + 4)]
        negative = (2, t + 4, t + 5)
        check_witness(rows, positives, negative)
    for t in range(16, last_column - 5, 8):
        positives = [
            (0, t - 1, t), (0, t + 1, t + 2), (3, t - 1, t + 1),
            (1, t, t), (1, t + 2, t + 2), (4, t, t + 1), (4, t + 2, t + 5),
        ]
        check_witness(rows, positives, (3, t + 1, t + 5))


def check_witness(rows, positives, negative):
    for a, b, c in positives:
        assert a <= b <= c and rows[a][b] == c
    a, b, c = negative
    assert a <= b <= c and rows[a][b] != c


def main():
    limit = 4096
    rows = compute_rows(limit)
    check_row_certificates(rows)
    check_sorted_models(rows, limit)
    check_obstructions(rows, limit)
    games = 0
    for a in range(len(BLOCKS)):
        for b in range(a, 41):
            for c in range(b, 41):
                assert losing((a, b, c), True) == (rows[a][b] == c)
                games += 1
    print(f"Five row certificates, both group models and both sorted witnesses verified through {limit}.")
    print(f"Direct game recursion verified all {games} sorted positions with a <= 4 and c <= 40.")


if __name__ == "__main__":
    main()
