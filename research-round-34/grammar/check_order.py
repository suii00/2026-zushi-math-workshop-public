"""Exact finite checks for Ordering.md. No random input or external tools."""

from collections import Counter
from itertools import groupby, product


def group_records(data, size):
    """Group variable-length integer tuples by stable passes on nonempty buckets."""
    lengths = [[] for _ in range(max((len(x) for x, _ in data), default=0)+1)]
    for record in data:
        lengths[len(record[0])].append(record)
    bins = [[] for _ in range(size)]
    for length, batch in enumerate(lengths):
        if not batch:
            continue
        for i in reversed(range(length)):
            touched = []
            for record in batch:
                x = record[0][i]
                assert 0 <= x < size
                if not bins[x]:
                    touched.append(x)
                bins[x].append(record)
            batch = []
            for x in touched:
                batch.extend(bins[x])
                bins[x].clear()
        for key, items in groupby(batch, lambda r: r[0]):
            yield key, sum(freq for _, freq in items)


def pieces(row):
    """Return the active intervals; -1 separates them."""
    for active, run in groupby(row, lambda v: v >= 0):
        if active:
            yield tuple(run)


def windows(row, size, limit):
    """Collect substrings of lengths 2 through limit, with multiplicities."""
    samples = [(run[i:i+2*limit], 1) for run in pieces(row)
               for i in range(0, len(run), limit)]
    records = []
    for context, freq in group_records(samples, size):
        for i in range(min(len(context), limit)):
            for m in range(2, 1+min(limit, len(context)-i)):
                records.append((context[i:i+m], freq))
    return list(group_records(records, size))


def terms(factors, length, scale):
    """Both tests are expressed as strict increase of the supplied tuple."""
    for word, count in factors:
        m = len(word)
        weight = m*m + (2*scale*count if m == length else 0)
        q = m//2 + 1
        for seq in (word[:q], word[-q:][::-1]):
            if len(set(seq)) == q:
                yield seq, weight


def expectation(seq, weight, bits, common):
    """Conditional expected contribution times 2**common."""
    low, high, free = 0, len(seq), 0
    for i, x in enumerate(seq):
        if bits[x] == 0:
            low = max(low, i+1)
        elif bits[x] == 1:
            high = min(high, i)
        else:
            free += 1
        if i and seq[i-1] > x:
            low = max(low, i)
            high = min(high, i)
    ways = max(0, high-low+1)
    return (weight * ways) << (common-free)


def realized(events, bits):
    def inc(seq):
        return all((bits[x], x) < (bits[y], y) for x, y in zip(seq, seq[1:]))

    return sum(w for seq, w in events if inc(seq))


def choose(events, size, common, audit):
    incident = [[] for _ in range(size)]
    bits = [-1] * size
    for seq, weight in events:
        for x in seq:
            incident[x].append((seq, weight))
    initial = sum(expectation(seq, w, bits, common) for seq, w in events)
    current = initial
    for x, relevant in enumerate(incident):
        values = []
        for b in (0, 1):
            bits[x] = b
            values.append(sum(expectation(seq, w, bits, common) for seq, w in relevant))
        assert sum(values) % 2 == 0
        unaffected = current - sum(values)//2
        if audit:
            # The independent check enumerates completions of the entire bit vector.
            for b in (0, 1):
                bits[x] = b
                suffix = size-x-1
                total = sum(realized(events, bits[:x+1]+list(extra))
                            for extra in product((0, 1), repeat=suffix))
                assert (total << common) == ((unaffected+values[b]) << suffix)
        bits[x] = int(values[1] < values[0])
        current = unaffected + min(values)
    assert current == realized(events, bits) << common
    assert current <= initial
    return bits


def check(row, scale, audit=False):
    length = 8*(1 + (scale-1).bit_length())
    size = max(row)+1
    factors = windows(row, size, 2*length)
    direct = Counter()
    for run in pieces(row):
        assert all(x != y for x, y in zip(run, run[1:]))
        for i in range(len(run)):
            for m in range(2, 1+min(len(run)-i, 2*length)):
                direct[run[i:i+m]] += 1
    assert sorted(factors) == sorted(direct.items())
    events = list(terms(factors, length, scale))
    best = choose(events, size, length+1, audit)
    test_bits = [best]
    if audit:
        test_bits.extend(product((0, 1), repeat=size))
    else:
        test_bits.extend(([0]*size, [x % 2 for x in range(size)]))
    longest = 0
    for bits in test_bits:
        blocks = set()
        for run in pieces(row):
            ranks = [(bits[x], x) for x in run]
            cuts = [0] + [i+1 for i in range(1, len(run)-1)
                          if ranks[i-1] > ranks[i] < ranks[i+1]] + [len(run)]
            blocks.update(run[a:b] for a, b in zip(cuts, cuts[1:]) if b-a >= 2)
        cost = sum(len(u)*min(len(u), scale) for u in blocks)
        assert cost <= realized(events, bits)
        longest = max(longest, max(map(len, blocks), default=0))
        if bits is best:
            chosen_cost = cost
    return len(factors), len(events), chosen_cost, longest


def main():
    assert __debug__
    count = 0
    for n in range(1, 8):
        for row in product(range(-1, 3), repeat=n):
            if any(x == y >= 0 for x, y in zip(row, row[1:])):
                continue
            check(row, n, True)
            count += 1
    print("exhaustive", count)
    for size, repeats in ((24, 1), (64, 4), (104, 17)):
        row = (tuple(range(size)) + (-1,))*repeats
        values = check(row, repeats)
        assert values[-1] > 16*(1+(repeats-1).bit_length())
        print("increasing", size, repeats, *values)
    row = tuple((i % 5 if i % 23 else -1) for i in range(1024))
    print("mixed", *check(row, 32))


if __name__ == "__main__":
    main()
