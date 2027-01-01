"""Finite checks for Rising.md, Python 3.12, no input or external packages."""
from itertools import combinations_with_replacement, product


def profile(word):
    """Sorted suffixes and their LCPs. Uses explicit suffixes only on small words."""
    n = len(word)
    suffixes = sorted(word[i:] for i in range(n))
    common = [0] * (n + 1)
    for u, v in zip(suffixes, suffixes[1:]):
        h = 0
        while h < min(len(u), len(v)) and u[h] == v[h]:
            h += 1
        common[h] += 1
    result, duplicates = [0] * (n + 1), 0
    for h in range(n, 0, -1):
        duplicates += common[h]
        result[h] = n - h + 1 - duplicates
    return result


def rigid():
    words = collapses = equal = 0
    for alphabet, limit in ((2, 12), (3, 8)):
        for n in range(2, limit + 1):
            for word in product(range(alphabet), repeat=n):
                words += 1
                p = profile(word)
                s = p[1]
                for h in range(1, n + 1):
                    assert p[h] == len({word[i:i+h] for i in range(n-h+1)})
                for k in range(1, n):
                    if p[k+1] <= p[k]:
                        collapses += 1
                        assert all(p[h] <= p[k] + h - k for h in range(k, n+1))
                    if s >= 2 and all(p[h] == s + h - 1 for h in range(1, k+2)):
                        assert 2 * (k + 1) <= n - s + 2
                        equal += 1
    examples = 0
    for n in range(4, 34):
        for s in range(2, n+1):
            for h in range(2, (n-s+2)//2+1):
                word = tuple(range(2, s)) + (0,) * (h-1) + (1,) + (0,) * (n-s+2-h)
                p = profile(word)
                assert len(word) == n and p[1:h+1] == list(range(s, s+h))
                assert all(p[u] <= s + u - 1 for u in range(h+1, n+1))
                examples += 1
    print("rigid", words, collapses, equal, examples)


def schedule(cap):
    j = len(cap) - 1
    k = next(i for i in range(1, j+1) if cap[i] >= 1 << (j-i))
    r = 1 << (j-k)
    b = [0] + [(min(c, r)-1)//8 for c in cap[1:k+1]]
    slots = [(t, i) for i in range(k, 0, -2) for t in range(b[i])]
    bits = sum(i for _, i in slots)
    total = sum(min(cap[i], 1 << (j-i)) for i in range(1, j+1))
    assert total <= 16 * (k + sum(b))
    assert 4 * bits >= k * sum(b)
    assert (b[-1] << (k+2)) <= 1 << (j-1)
    return k, slots, bits


def schedules():
    count = 0
    for j in range(3, 12):
        for row in combinations_with_replacement((1, 2, 8, 9, 16, 17, 25, 33), j):
            schedule((0,) + row)
            count += 1
    print("schedules", count)


def realize(j, s, cap, index):
    k, slots, bits = schedule(cap)
    assert 0 <= index < 1 << bits and s <= 1 << (j-1)
    word = list(range(2, s)) + [0] * ((1 << j) - s + 2)
    if not slots:
        word[s-2] = 1
    for t, i in slots:
        place = (1 << i) + (index & ((1 << i)-1))
        pos = s-2 + (t << (k+2)) + place-1
        assert 0 <= pos < len(word) and word[pos] == 0
        word[pos] = 1
        index >>= i
    assert not index
    return tuple(word)


def samples():
    trials = windows = exhaustive = nonempty = 0
    for j in range(7, 11):
        s, n = j*j, 1 << j
        rows = {(0,) + tuple(1 if (1 << i) <= h else s for i in range(1, j+1))
                for h in (1, 2, 3, j, 2*j, n//4, n)}
        for shift in range(1, 6):
            rows.add((0,) + tuple(min(s, 1 + 8 * max(0, i-shift))
                                   for i in range(1, j+1)))
        for cap in sorted(rows):
            _, slots, bits = schedule(cap)
            if bits <= 7:
                indices = range(1 << bits)
                exhaustive += 1
            else:
                indices = (0, (1 << bits)-1, ((1 << bits)-1)//3, (1 << bits)//7)
            outputs = set()
            for index in indices:
                word = realize(j, s, cap, index)
                assert word not in outputs
                outputs.add(word)
                p = profile(word)
                assert len(word) == n and p[1] == s
                for h in range(2, n+1):
                    coefficient = cap[h.bit_length()-1]
                    assert p[h] <= s + coefficient * (h-1)
                    if slots and coefficient == 1:
                        assert p[h] == s + h - 1
                    windows += 1
                trials += 1
                nonempty += bool(slots)
    # Adjacent dyadic intervals can put two consecutive ones in a short window.
    word = (2, 3) + (0,) * 6 + (1, 1) + (0,) * 8
    assert profile(word)[1:3] == [4, 6]
    print("samples", trials, nonempty, windows, exhaustive)
    print("adjacent", *profile(word)[1:3])


def rank_tests():
    # Compare the number of feasible increasing bit strings with direct enumeration.
    count = full = 0
    for length in range(1, 6):
        for v in product(range(4), repeat=length):
            for assigned in range(5):
                for prefix in product(range(2), repeat=assigned):
                    valid = 0
                    if len(set(v)) == len(v):
                        for cut in range(length+1):
                            bits = tuple(int(i >= cut) for i in range(length))
                            if any(x < assigned and prefix[x] != bit for x, bit in zip(v, bits)):
                                continue
                            if any(v[i-1] > v[i] and i != cut for i in range(1, length)):
                                continue
                            valid += 1
                    unknown = len(set(v) - set(range(assigned)))
                    explicit = 0
                    for suffix in product(range(2), repeat=4-assigned):
                        values = prefix + suffix
                        ranks = [(values[x], x) for x in v]
                        explicit += all(x < y for x, y in zip(ranks, ranks[1:]))
                    assert explicit << unknown == valid << (4-assigned)
                    count += 1
            if any(a == b for a, b in zip(v, v[1:])):
                continue
            for bits in product(range(2), repeat=4):
                ranks = [(bits[x], x) for x in v]
                if not any(x > y < z for x, y, z in zip(ranks, ranks[1:], ranks[2:])):
                    mid = length // 2
                    assert (all(ranks[i] < ranks[i+1] for i in range(mid)) or
                            all(ranks[-i-1] < ranks[-i-2] for i in range(mid)))
                full += 1
    print("rank", count, full)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    rigid()
    schedules()
    samples()
    rank_tests()
