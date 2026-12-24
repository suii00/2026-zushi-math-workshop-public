"""Certify the first ten completion rows and count the row-nine query fibres."""

from collections import Counter
from dataclasses import dataclass
from math import lcm


@dataclass(frozen=True)
class Row:
    start: int
    period: int
    offsets: tuple

    def value(self, b):
        index = b if b < self.start else self.start + (b - self.start) % self.period
        return b + self.offsets[index]

    def periodic_offset(self, phase):
        return self.offsets[self.start + phase % self.period]


def observe(height, columns):
    completions = []
    for a in range(height + 1):
        previous = set()
        row = []
        for b in range(columns):
            excluded = previous | {earlier[b] for earlier in completions}
            if a or b:
                excluded.add(a ^ b)
            c = 0
            while c in excluded:
                c += 1
            row.append(c)
            previous.add(c)
        completions.append(row)
    return completions


def candidate(completions):
    offsets = tuple(c - b for b, c in enumerate(completions))
    midpoint = len(offsets) // 2
    period = next(p for p in range(1, midpoint)
                  if offsets[midpoint:-p] == offsets[midpoint + p:])
    first = midpoint
    while first and offsets[first - 1] == offsets[first - 1 + period]:
        first -= 1
    word = offsets[first:first + period]
    assert all(word != word[p:] + word[:p] for p in range(1, period))
    return Row(first, period, offsets[:first + period])


def legal_replay(rows):
    rows = tuple(rows)
    results = []
    for a, row in enumerate(rows):
        radius = a + 1
        assert all(abs(d) <= radius for d in row.offsets)
        joint = lcm(1 << a.bit_length(), *(r.period for r in rows[:a + 1]))
        stable = radius + 1 + max(r.start for r in rows[:a + 1])
        for b in range(stable + joint):
            partner = row.value(b)
            assert partner >= 0 and row.value(partner) == b
            blocked = {older.value(b) for older in rows[:a]}
            if a or b:
                blocked.add(a ^ b)
            assert partner not in blocked
            for c in range(max(0, b - radius), partner):
                assert row.value(c) <= b or c in blocked
        results.append((a, row.start, row.period, stable + joint))
    return results


def fibres(row, mod):
    power = row.period & -row.period
    period = row.period // power
    weights = range(lcm(period, mod))
    expected = tuple(k for k in weights if k % mod == 0)
    output = Counter()
    correct = []
    for residue in range(row.period):
        for step in range(0, row.period, power):
            values = tuple(row.periodic_offset(residue + step * k) for k in weights)
            for d in set(values):
                hits = tuple(k for k, value in enumerate(values) if value == d)
                output[len(hits)] += 1
                if hits == expected:
                    correct.append((residue, step, d, True))
                elif tuple(k for k in weights if k not in hits) == expected:
                    correct.append((residue, step, d, False))
    return sorted(output.items()), correct


def main():
    rows = [candidate(values) for values in observe(9, 256)]
    print("legal replay (row, start, period, columns)", legal_replay(rows))
    nine = rows[9]
    word = nine.offsets[-nine.period:]
    print("row nine word", word)
    assert (nine.start, nine.period) == (20, 10)
    counts, correct = fibres(nine, 5)
    print("fibre cardinality histogram over realized displacements", counts)
    print("single-query or complemented-query MOD5 decoders", correct)
    assert counts == [(2, 40), (3, 40), (5, 10)] and not correct
    probes = [{j for j in range(5) if nine.value(16 * (5 + j) + r) == 16 * (5 + j) + r + 5}
              for r in (3, 5)]
    assert probes == [{0, 2}, {0, 3}]
    print("two-query accepting sets", [sorted(s) for s in probes])


if __name__ == "__main__":
    main()
