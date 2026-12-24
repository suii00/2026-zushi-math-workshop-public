"""Classify newly discovered positive values by the preceding term's occurrence rank."""
from array import array
from collections import Counter, defaultdict
from pathlib import Path
import sys


def fast(length):
    last = array('I', [0]) * length  # zero = unseen; otherwise index + 1.
    rank = bytearray(length)  # Values saturate at 5 because later ranks are grouped.
    histogram = Counter()
    from_small = Counter()
    firsts = [0]
    recent = []
    value = 0
    for i in range(length):
        prior = last[value]
        r = min(rank[value] + 1, 5)
        last[value] = i + 1
        rank[value] = r
        gap = i + 1 - prior if prior else 0
        if i+1 < length and gap and not last[gap]:
            histogram[r] += 1
            if value < 10:
                from_small[value] += 1
            if len(firsts) < 50:
                firsts.append(gap)
            if r == 2 and len(recent) < 5:
                recent.append((prior-1, i, value, gap))
        value = gap
    return histogram, from_small, firsts, recent


def by_positions(length):
    # Two independent phases: build the sequence, then group first appearances.
    pos = defaultdict(list)
    word = [0]
    for i in range(length-1):
        x = word[-1]
        word.append(i-pos[x][-1] if pos[x] else 0)
        pos[x].append(i)
    pos[word[-1]].append(length-1)
    from bisect import bisect_right
    histogram = Counter()
    small = Counter()
    firsts = sorted(pos, key=lambda x: pos[x][0])
    for gap in firsts[1:]:
        i = pos[gap][0]-1
        x = word[i]
        r = bisect_right(pos[x], i)
        assert r >= 2 and pos[x][r-1]-pos[x][r-2] == gap
        if i+2 < length:
            assert word[i+2] == 0
            if r == 2:
                assert word[i-gap+1] == 0
        histogram[min(r,5)] += 1
        if x < 10:
            small[x] += 1
    return histogram, small, firsts[:50]


if __name__ == '__main__':
    assert fast(100_000)[:3] == by_positions(100_000)
    h, s, firsts, examples = fast(50_000_000)
    print('positive discoveries:', sum(h.values()), 'rank histogram (5=5+):', sorted(h.items()))
    print('preceding value 0..9:', [s[x] for x in range(10)])
    print('second-occurrence examples (first index, second index, term, new gap):',examples)
    print('first 50 values in discovery order:', firsts)
    if len(sys.argv) > 1:
        expected = [tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()
                    if line.strip() and not line.lstrip().startswith('#')]
        assert expected[:50] == list(enumerate(firsts,1))
        print('OEIS A171897, indices 1..50: match')
