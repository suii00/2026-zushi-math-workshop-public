"""Phase recovery from a fixed seam, heights 516 through 526."""
from functools import cache
from itertools import combinations
from pathlib import Path


def masks():
    table = Path(__file__).with_name("planes16.txt")
    positions = {}
    for b, line in enumerate(table.read_text().splitlines(), start=516):
        if b > 526:
            break
        height, coords, *columns = line.split()
        support = int(coords, 16)
        assert int(height) == b and support.bit_count() == len(columns)
        for token in columns:
            i = (support & -support).bit_length()-1
            support &= support-1
            mask = int(token, 16)
            assert i < b and 0 < mask <= 65535 and not mask & 1
            positions.setdefault(mask, []).append((b, i))
    return positions


def main():
    pos = masks()
    all_bits = 0xffff
    targets = (0xaaaa, 0xcccc, 0xf0f0, 0xff00)
    labels = {m: tuple((m >> j) & 1 for j in range(16)) for m in pos}
    assert len(pos) == 16
    paired = []
    for j in range(8):
        bits = [p for m, points in pos.items() if labels[m][j] != labels[m][j+8]
                for p in points]
        assert len(bits) == 1 and bits[0][0] == 526
        paired.append(bits[0][1])
    print("paired positions", *paired)
    must = tuple(m for m in pos if m >> 8 != m & 255)
    rest = tuple(m for m in pos if m not in must)
    assert len(must) == 5

    @cache
    def decision(remaining, full):
        if remaining.bit_count() == 1:
            return 0
        if not full and (remaining < 256 or remaining & 255 == 0):
            return 0
        return 1+min(max(decision(remaining & m, full),
                         decision(remaining & ~m, full))
                     for m in pos if 0 < remaining & m < remaining)

    def fixed(full):
        for n in range(len(rest)+1):
            for extra in combinations(rest, n):
                read = must+extra
                rows = [tuple(labels[m][j] for m in read) for j in range(16)]
                if full and len(set(rows)) == 16:
                    return len(read)
                if not full and set(rows[:8]).isdisjoint(rows[8:]):
                    return len(read)
        raise AssertionError

    # Every mask in must is essential to recover the top bit. A combination
    # of these masks can be periodic modulo 8 only when it is empty.
    parity = 0
    for m in must:
        parity ^= m
    correction = targets[-1] ^ parity
    assert correction == 0x5454

    def linear(full):
        need = set(targets[:3]) if full else set()
        need.add(correction)
        for n in range(len(rest)+1):
            for extra in combinations(rest, n):
                span = {0}
                for m in extra:
                    span |= {x ^ m for x in span}
                if need <= span:
                    return len(must)+n
        raise AssertionError

    for full, expected in ((False, (3, 6, 7)), (True, (4, 8, 11))):
        costs = decision(all_bits, full), fixed(full), linear(full)
        print("all digits" if full else "top digit", *costs)
        assert costs == expected


if __name__ == "__main__":
    main()
