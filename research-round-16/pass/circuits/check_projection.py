"""Verify the fixed low digits used to project modular counting into pass-Nim."""
import argparse
from dataclasses import dataclass
from pathlib import Path
from struct import unpack, unpack_from


@dataclass
class Row:
    first: int
    period: int
    offsets: bytes

    def delta(self, b):
        index = b if b < self.first else self.first + (b - self.first) % self.period
        return unpack_from("<h", self.offsets, 2 * index)[0]


def load_rows(path, highest):
    rows = []
    with path.open("rb") as stream:
        assert stream.read(8) == b"PASSRBIN"
        for a in range(highest + 1):
            index, first, period = unpack("<III", stream.read(12))
            assert index == a and period > 0
            length = 2 * (first + period)
            word = stream.read(length)
            assert len(word) == length
            rows.append(Row(first, period, word))
    return rows


def projection(rows, a, m, width, r, s, stride, seed, bits_per_block):
    row = rows[a]
    w = 1 << width
    radix = 1 << bits_per_block
    assert 0 < stride < radix and radix % m == 1
    assert max(a, r, s) < w and r <= s
    assert w * stride * seed + r >= row.first
    assert (w * stride * m) % row.period == 0
    accepted = [j for j in range(m)
                if row.delta(w * stride * (seed + j) + r) == s - r]
    assert accepted == [0]
    # Independently build actual columns for all bit strings of length up to 11.
    cases = 0
    for length in range(12):
        for input_word in range(1 << length):
            z = stride * seed
            for position in reversed(range(length)):
                block = stride if input_word & (1 << position) else 0
                z = (z << bits_per_block) | block
            b, c = (z << width) | r, (z << width) | s
            assert a <= b <= c
            assert (row.delta(b) == c - b) == (bin(input_word).count("1") % m == 0)
            cases += 1
    print("MOD", m, "heap", a, "period", row.period, "accepted shifts", accepted,
          "binary strings checked", cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    rows = load_rows(args.archive, 37)
    nine = rows[9]
    assert (nine.first, nine.period) == (20, 10)
    a = [k for k in range(5) if nine.delta(16 * (5 + k) + 3) == 5]
    b = [k for k in range(5) if nine.delta(16 * (5 + k) + 5) == 5]
    assert a == [0, 2] and b == [0, 3]
    print("row 9 MOD5 via two P tests: accepting sets", a, b)
    projection(rows, 10, 5, 4, 0, 5, 2, 5, 4)
    projection(rows, 27, 15, 5, 5, 18, 4, 50, 4)
    projection(rows, 37, 225, 6, 11, 29, 16, 456, 60)
    odd_primes = set()
    runs = []
    for a, row in enumerate(rows):
        rest = row.period
        while rest % 2 == 0:
            rest //= 2
        prime = 3
        while prime <= rest:
            while rest % prime == 0:
                odd_primes.add(prime)
                rest //= prime
            prime += 2
        if not runs or runs[-1][1] != sorted(odd_primes):
            runs.append((a, sorted(odd_primes)))
    assert runs == [(0, []), (9, [5]), (27, [3, 5])]
    print("first rows with each cumulative set of odd prime factors:", runs)


if __name__ == "__main__":
    main()
