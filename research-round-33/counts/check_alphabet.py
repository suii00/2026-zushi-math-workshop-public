"""Checks for Alphabet.md. No external data or packages."""
from bisect import bisect_left, bisect_right
from itertools import product
from random import Random


def encode(m, sigma):
    digits = 1
    while sigma**digits < 2*m:
        digits += 1
    width = 2*digits + 3
    codes = []
    for j in range(2*m):
        code = [0, 0, 1]
        for e in reversed(range(digits)):
            code.extend((j // sigma**e % sigma, 1))
        assert len(code) == width
        codes.append(bytes(code))
    return codes


def recover(source, codes, seed):
    """Use one randomly split grammar with sharing by expansion."""
    width = len(codes[0])
    key = {code: j for j, code in enumerate(codes)}
    text = b''.join(codes[c] for c in source)
    rng = Random(seed)
    rules, values, phases = {}, {}, {}

    def build(begin, end):
        word = text[begin:end]
        phases.setdefault(word, set()).add(begin % width)
        if word not in rules:
            if len(word) == 1:
                rules[word] = None
            else:
                cut = rng.randrange(begin + 1, end)
                left, right = build(begin, cut), build(cut, end)
                rules[word] = left, right
        return word

    root = build(0, len(text))

    def short(word, phase):
        assert len(word) < 2*width
        pos = (-phase) % width
        if pos + width <= len(word):
            return bytes([key[word[pos:pos+width]]])
        return b''

    for word, children in rules.items():
        if len(word) < 2*width:
            continue
        left, right = children
        assert len(phases[word]) == 1
        pos = word.index(b'\x00\x00')
        phase = (-pos) % width
        assert phase in phases[word]
        mid = (phase + len(left)) % width
        prefix = values[left] if left in values else short(left, phase)
        suffix = values[right] if right in values else short(right, mid)
        crossing = b''
        if mid and len(left) >= mid and len(right) >= width - mid:
            crossing = bytes([key[left[-mid:] + right[:width-mid]]])
        values[word] = prefix + crossing + suffix
    assert values[root] == source
    return len(values), sum(len(v) > 1 for v in phases.values())


def check_dictionary(text, sigma, width):
    """Width-digit values in a backward pass, including the padded end."""
    back = 0
    for i in reversed(range(len(text))):
        back = text[i] * sigma**(width-1) + back // sigma
        value = 0
        for length in range(1, min(width, len(text)-i)+1):
            value = sigma * value + text[i+length-1]
            assert back // sigma**(width-length) == value


def lower(sigma, power, cap):
    n = sigma**power
    m = min(cap, n // power) // 128
    assert m and cap >= sigma and 2*m <= 256
    codes = encode(m, sigma)
    width = len(codes[0])
    count = (n - sigma + 2) // (m * width)
    assert count >= 9
    rng = Random(11)
    source = bytearray()
    for x in range(m):
        factor = bytearray([2*x]) * count
        place = 1
        while 2 * place <= count:
            factor[rng.randrange(place, 2*place)-1] += 1
            place *= 4
        source.extend(factor)
    encoded = b''.join(codes[x] for x in source)
    text = (bytes(range(2, sigma)) + encoded).ljust(n, b'\x01')
    assert len(text) == n and len(set(text)) == sigma
    for h in range(1, (n + cap - 1) // cap):
        distinct = len({text[i:i+h] for i in range(n-h+1)})
        assert distinct <= h*cap
    w = 1
    while sigma**(w+1) <= cap:
        w += 1
    check_dictionary(text, sigma, w)
    long_count, mixed_short = recover(bytes(source), codes, seed=23)
    print("code", sigma, n, cap, m, width, long_count, mixed_short)


def check_periods(text, seed):
    """Independently implement restricted block compression (Definition 3.5)."""
    names, sizes = {}, []

    def symbol(rule, length):
        if rule not in names:
            names[rule] = len(sizes)
            sizes.append(length)
        return names[rule]

    rng = Random(seed)
    row = [symbol(('T', c), 1) for c in text]
    boundaries = []
    largest = {}
    runs = 0
    num = den = 1
    while len(row) > 1:
        assert num < 8 * len(text) * den
        for repeated in (True, False):
            threshold = num // den
            active = sorted({v for v in row if sizes[v] <= threshold})
            rng.shuffle(active)
            rank = {v: k for k, v in enumerate(active)}
            order = [rank.get(v, -1) for v in row]
            cuts = [0]
            for i in range(len(row)-1):
                if repeated:
                    cut = order[i] < 0 or row[i] != row[i+1]
                else:
                    cut = (min(order[i], order[i+1]) < 0
                           or (i > 0 and order[i-1] > order[i] < order[i+1]))
                if cut:
                    cuts.append(i+1)
            cuts.append(len(row))
            output, offset = [], [0]
            for a, b in zip(cuts, cuts[1:]):
                x = row[a]
                total = sum(sizes[y] for y in row[a:b])
                if a+1 == b:
                    y = x
                elif repeated:
                    assert 8 * sizes[x] * den > num
                    y = symbol(('R', x, b-a), total)
                    if x not in largest or largest[x][0] < b-a:
                        largest[x] = b-a, len(boundaries), offset[-1]
                    runs += 1
                else:
                    y = symbol(('J', *row[a:b]), total)
                output.append(y)
                offset.append(offset[-1]+total)
            assert offset[-1] == len(text)
            boundaries.append(offset)
            row = output
        num *= 4
        den *= 3

    seen = set()
    for x, (k, stage, start) in largest.items():
        p = sizes[x]
        token = text[start:start+p]
        assert token * k == text[start:start+p*k]
        h = 1 << ((2048*p - 1).bit_length())
        if h > k*p:
            continue
        length = (token + token).find(token, 1)
        block = token[:length]
        key = min(block[j:] + block[:j] for j in range(length))
        while h <= k*p:
            assert (h, key) not in seen
            seen.add((h, key))
            points = boundaries[stage]
            assert bisect_right(points, start + h//4) == bisect_left(points, start + 3*h//4)
            h *= 2
    return runs, len(seen)


def main():
    for args in ((2, 14, 512), (3, 9, 512), (4, 7, 1024),
                 (5, 6, 768), (8, 5, 8192), (10, 4, 512)):
        lower(*args)
    total = count = 0
    for length in range(1, 10):
        for digits in product(range(2), repeat=length):
            total += check_periods(bytes(digits), 88)[0]
            count += 1
    print("binary", count, total)
    text = b'Z'.join(x * 8192 for x in
                     (b'a', b'ab', b'ba', b'abc', b'abcaa', b'abcabbc', b'abbacbbabac'))
    print("run checks", *(check_periods(text, j) for j in range(3)))


if __name__ == "__main__":
    main()
