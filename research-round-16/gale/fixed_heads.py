"""Prove completion-row periods by detecting equal states of the exact greedy recurrence."""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from math import lcm


@dataclass(frozen=True)
class Row:
    # Offsets f(c)-c for the transient and one full cycle.
    prefix: tuple
    cycle: tuple
    repeat: tuple

    def value(self, c):
        i = c - len(self.prefix)
        return c + (self.prefix[c] if i < 0 else self.cycle[i % len(self.cycle)])


def minimal_row(offsets, begin, end):
    word = offsets[begin:end]
    # Compute the least cyclic period by the prefix function.
    border = [0] * len(word)
    for i in range(1, len(word)):
        j = border[i-1]
        while j and word[j] != word[i]:
            j = border[j-1]
        border[i] = j + (word[j] == word[i])
    p = len(word) - border[-1]
    if len(word) % p:
        p = len(word)
    start = begin
    while start and offsets[start-1] == offsets[start-1+p]:
        start -= 1
    return Row(tuple(offsets[:start]), tuple(offsets[start:start+p]), (begin, end))


@lru_cache(maxsize=None)
def fixed_row(a, b):
    if not 0 <= a <= b or b == 0:
        raise ValueError("the fixed heads must be ordered and at least one positive")
    if a == 0:
        period = 1 << (b-1).bit_length()
        seq = [0] + [1+((b-1)^(c-1))-c for c in range(1,period+1)]
        return minimal_row(seq,1,period+1)
    parents = [fixed_row(i,b) for i in range(a)] + [
        fixed_row(min(a,j),max(a,j)) for j in range(b)]
    d = a+b
    phase = lcm(*(len(row.cycle) for row in parents))
    ready = max(d, *(len(row.prefix) for row in parents))
    seen, used, offsets = {}, set(), []
    c = 0
    while True:
        if c >= ready:
            mask = sum(1 << i for i in range(2*d) if c-d+i in used)
            assert bin(mask).count("1") == d
            state = (c % phase, mask)
            if state in seen:
                return minimal_row(offsets, seen[state], c)
            seen[state] = c
        blocked = {row.value(c) for row in parents}
        value = max(0, c-d)
        while value in blocked or value in used:
            value += 1
        assert value <= c+d
        offsets.append(value-c)
        used.add(value)
        if c >= d:
            # Nothing below the next moving window can enter a future mex.
            used.remove(c-d)
        c += 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("heads", type=int, nargs=2, metavar=("A","B"))
    args = p.parse_args()
    a,b = sorted(args.heads)
    row = fixed_row(a,b)
    print(f"heads ({a},{b}); first equal states {row.repeat}; least start {len(row.prefix)}; least period {len(row.cycle)}")
    print("initial completion values:", [row.value(c) for c in range(len(row.prefix))])
    print("repeating offsets:", list(row.cycle))


if __name__ == "__main__":
    main()
