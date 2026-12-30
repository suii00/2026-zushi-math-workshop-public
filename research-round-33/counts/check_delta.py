"""Checks for Delta.md. All strings and all tested periods are explicit."""
from bisect import bisect_left, bisect_right
from itertools import product

from check_factor import Parse, ceil_div


def cycle(word):
    """Represent a bi-infinite periodic word up to translation."""
    first = (word + word).find(word, 1)
    primitive = word[:first]
    return min(primitive[i:] + primitive[:i] for i in range(first))


def check_left(text, h):
    seen = set()
    witnesses = set()
    padded = b"\xff" * h + text
    assert 255 not in text
    for start in range(len(text) - h + 1):
        part = text[start:start+h]
        p = next((p for p in range(1, h // 8 + 1) if part[p:] == part[:-p]), None)
        if p is None:
            continue
        key = cycle(part[:p])
        if key in seen:
            continue
        seen.add(key)
        while start > 0 and text[start-1] == text[start-1+p]:
            start -= 1
        end = h + start
        assert padded[end-1] != padded[end-1+p]
        for j in range(1, h // 2 + 1):
            window = padded[end-j:end-j+h]
            assert window not in witnesses
            witnesses.add(window)
    assert len(witnesses) == len(seen) * (h // 2)
    assert len(witnesses) <= len({text[s:s+h] for s in range(len(text) - h + 1)}) + h
    return len(seen), len(witnesses)


def tables(parse, root, width, bits):
    """Each new byte concatenation in the output construction costs one rule."""
    values, translated = [], []
    highest = {}
    for rule in parse.rules[:root+1]:
        kind, *args = rule
        if kind == 'T':
            value = bytes(args)
        elif kind == 'J':
            value = b''.join(values[i] for i in args[1:])
        else:
            t, x, k = args
            value = values[x] * k
            highest[t, x] = max(k, highest.get((t, x), 0))
        values.append(value)
    radix = 1 << bits
    table = {}
    cost = 0

    def join(a, b):
        nonlocal cost
        if a and b:
            cost += 1
        return a + b

    def short(value):
        assert len(value) <= width
        return value

    for index, rule in enumerate(parse.rules[:root+1]):
        kind, *args = rule
        if len(values[index]) <= width:
            result = short(values[index])
        elif kind == 'J':
            result = b''
            for x in args[1:]:
                result = join(result, translated[x])
        else:
            assert kind == 'R'
            t, x, k = args
            a = max(1, width // len(values[x]))
            if (t, x) not in table:
                base = translated[x] if a == 1 else short(values[x] * a)
                quotient = highest[t, x] // a
                rows = []
                while quotient:
                    digits = [b'', base]
                    for _ in range(2, min(quotient, radix) + 1):
                        digits.append(join(digits[-1], base))
                    rows.append(digits)
                    base = digits[-1]
                    quotient //= radix
                table[t, x] = rows
            q, r = divmod(k, a)
            result = short(values[x] * r)
            for digits in table[t, x]:
                q, j = divmod(q, radix)
                result = join(result, digits[j])
            assert not q
        assert result == values[index]
        translated.append(result)
    return translated[root], cost


def intervals(text, key, h):
    """All maximal p-periodic intervals carrying the specified phase class."""
    p = len(key)
    begin = 0
    for i in range(p, len(text) + 1):
        if i < len(text) and text[i] == text[i-p]:
            continue
        if i - begin >= h and cycle(text[begin:begin+p]) == key:
            yield begin, i
        begin = i - p + 1


def witness(parse, text, t, start, k, p, token):
    """First success among all offsets, stopping if (3) is impossible."""
    height = ceil_div(3**t, 2**t)
    s = start + (k - 1) // 2 * p
    length = 8 * height
    while 8 * length <= k * p:
        for j in range(height):
            left = s + j - length // 2
            assert start <= left and left + length <= start + k * p
            local = text[left:left+length]
            for level, (points, symbols, buffer) in enumerate(parse.levels(local)):
                if level == t:
                    break
            assert level == t
            if 4 * buffer <= length:
                index = points.index(s-left)
                assert symbols[index] == token and points[index+1] == s-left+p
                return length
        length *= 2
    return None


def injection(text):
    parse = Parse(len(text))
    levels = list(parse.levels(text))
    root = levels[-1][1][0]
    costs = []
    for width, bits in ((1, 2), (7, 3), (29, 1)):
        value, cost = tables(parse, root, width, bits)
        assert value == text
        costs.append(cost)

    assigned = set()
    tested = 0
    for t, (points, row, _) in enumerate(levels[:-1]):
        maximum = {}
        for i, sym in enumerate(levels[t+1][1]):
            rule = parse.rules[sym]
            if rule[0] != 'R' or rule[1] != t:
                continue
            _, _, x, k = rule
            if (x not in maximum) or maximum[x][0] < k:
                maximum[x] = k, levels[t+1][0][i]

        for x, (k, s) in maximum.items():
            p = parse.length[x]
            token = text[s:s+p]
            assert text[s:s+p*k] == token * k
            length = witness(parse, text, t, s, k, p, x)
            if length is None:
                continue
            key = cycle(token)
            h = 1 << ((8 * length - 1).bit_length())
            while h <= k*p:
                assert (h, key) not in assigned
                assigned.add((h, key))
                found = False
                for begin, end in intervals(text, key, h):
                    # Union of all central halves of the length-h windows here.
                    lo, hi = begin + h // 4, end - h // 4
                    u = bisect_right(points, lo) - 1
                    v = bisect_left(points, hi)
                    assert u < v and all(y == x for y in row[u:v])
                    after = levels[t+1][0]
                    assert bisect_right(after, lo) == bisect_left(after, hi)
                    found = True
                    tested += 1
                assert found
                h *= 2
    return len(assigned), tested, costs


def sparse():
    all_words = set()
    n = 32
    for indices in product(*(range(4**j, 2 * 4**j) for j in range(3))):
        text = bytes(int(i in indices) for i in range(1, n+1))
        all_words.add(text)
        for h in range(1, n + 1):
            assert len({text[i:i+h] for i in range(n-h+1)}) <= 2*h
    assert len(all_words) == 64
    return len(all_words)


def main():
    print("sparse", sparse())
    # Include every binary primitive period of length <= 8, with arbitrary phase.
    text = b''.join(bytes(w) * 64 + b'\x02'
                    for p in range(1, 9) for w in product(range(2), repeat=p))
    print("left", *check_left(text, 64))

    sample = bytearray()
    for i, token in enumerate((b'a', b'ab', b'abc', b'aaab', b'abcaa', b'accbabcb')):
        sample.extend(token * (16384 // len(token) + 19*i))
        sample.extend(b'Z')
        sample.extend((token[1:] + token[:1]) * (8192 // len(token) + 7*i))
        sample.extend(b'XY')
    print("bases, intervals, costs", *injection(bytes(sample)))


if __name__ == "__main__":
    main()
