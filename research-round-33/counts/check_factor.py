"""Finite checks for Factor.md. Explicit expansions only on the stated inputs."""
from itertools import islice, product
from math import isqrt
from random import Random


def ceil_div(x, y):
    return (x + y - 1) // y


def sparse(n, d, c):
    """Integer d >= 2 suffices for these checks."""
    s = 1
    while c * s**d < n * 4**d:
        s += 1
    r = d - 1
    m = (2 * r + 2) * s
    choices = product(range(1, c // 2 + 1), *[range(s) for _ in range(r)])
    word = bytearray()
    for mark, *digits in islice(choices, ceil_div(n, m)):
        block = bytearray(m)
        block[:2] = bytes([mark, mark])
        for j, u in enumerate(digits, 1):
            block[2 * j * s + u] = 1
        word.extend(block)
    text = bytes(word[:n])
    assert len(text) == n and n >= 4 * m
    for h in range(1, s + 1):
        assert len({text[i:i+h] for i in range(n - h + 1)}) <= c * h
    assert c * s**d >= n
    assert len({text[i:i+2*m] for i in range(n - 2 * m + 1)}) == n - 2 * m + 1
    print("sparse", d, c, n, m, n - 2 * m + 1)
    return text


class Parse:
    def __init__(self, n):
        self.n = n
        self.rng = Random(12907)
        self.ranks = {}
        self.num = {}
        self.rules = []
        self.length = []

    def node(self, key, size):
        if key not in self.num:
            self.num[key] = len(self.rules)
            self.rules.append(key)
            self.length.append(size)
        return self.num[key]

    def priority(self, stage, symbol):
        key = (stage, symbol)
        if key not in self.ranks:
            self.ranks[key] = self.rng.getrandbits(128)
        return self.ranks[key], symbol

    def step(self, stage, row, pos, buffer):
        top, bot = 3**stage, 2**stage
        h = ceil_div(top, bot)
        left, right = buffer + 4 * h, pos[-1] - buffer - 4 * h
        kl = kr = 0
        size = self.length
        single = []
        for j, x in enumerate(row):
            eligible = size[x] * bot <= top
            single.append(eligible and (j == 0 or row[j-1] != x)
                          and (j+1 == len(row) or row[j+1] != x))
        order = [self.priority(stage, x) for x in row]

        def anchors(i, end):
            return [j for j in range(i + 2, end - 1)
                    if order[j-1] > order[j] < order[j+1]]

        out = []
        i = 0
        while i < len(row):
            x = row[i]
            if size[x] * bot > top:
                out.append(x)
                i += 1
                continue
            end = i + 1
            if not single[i]:
                while end < len(row) and row[end] == x:
                    end += 1
                assert end - i >= 2 and 3 * size[x] * bot >= top
                out.append(self.node(('R', stage, x, end - i), pos[end] - pos[i]))
                i = end
                continue
            while end < len(row) and single[end]:
                end += 1
            if left < right and (pos[i] < left < pos[end] or pos[i] < right < pos[end]):
                a, b = i, end
                while a < b and pos[a] < left:
                    a += 1
                while b > a and pos[b] > right:
                    b -= 1
                cuts = anchors(a, b)
                if pos[i] < left < pos[end]:
                    kl = (cuts[0] if cuts else b) - a
                if pos[i] < right < pos[end]:
                    kr = b - (cuts[-1] if cuts else a)

            if end == i + 1:
                out.append(x)
                i = end
                continue
            for stop in anchors(i, end) + [end]:
                assert stop - i >= 2
                while i < stop:
                    after = i + (3 if stop - i == 3 else 2)
                    args = row[i:after]
                    out.append(self.node(('J', stage, *args), pos[after] - pos[i]))
                    i = after
        return out, buffer + (10 + kl + kr) * h

    def levels(self, text):
        row = [self.node(('T', x), 1) for x in text]
        stage = buffer = 0
        while True:
            pos = [0]
            for v in row:
                pos.append(pos[-1] + self.length[v])
            assert pos[-1] == len(text)
            assert all(3 * (pos[i+2] - pos[i]) * 2**stage >= 2 * 3**stage
                       for i in range(len(row)-1))
            yield pos, row, buffer
            if 2 * 3**stage > 3 * self.n * 2**stage:
                assert len(row) == 1
                return
            row, buffer = self.step(stage, row, pos, buffer)
            stage += 1

    def binary(self, root, m):
        """Translate all run powers using the two-digit table of section 6."""
        table = {}
        terms = []
        image = {}

        def add(word):
            terms.append(word)
            return len(terms) - 1

        def join(a, b):
            if a is None or b is None:
                return a if b is None else b
            return add(terms[a] + terms[b])

        def power(stage, child, k):
            key = (stage, child)
            limit = ceil_div(m * 2**stage, 3**stage)
            base = 1 + isqrt(limit)
            if key not in table:
                powers = []
                cur = image[child]
                for _ in range(2):
                    digits = [None, cur]
                    for j in range(2, base + 1):
                        digits.append(join(digits[-1], cur))
                    cur = digits[-1]
                    powers.append(digits)
                table[key] = powers

            def lookup(count):
                lo, hi = table[key]
                return join(lo[count % base], hi[count // base])

            quotient, rem = divmod(k, limit)
            result, cur = lookup(rem), lookup(limit)
            while quotient:
                if quotient % 2:
                    result = join(result, cur)
                quotient //= 2
                if quotient:
                    cur = join(cur, cur)
            return result

        for k, (kind, *args) in enumerate(self.rules[:root + 1]):
            if kind == 'T':
                image[k] = add(bytes(args))
            elif kind == 'J':
                y = None
                for child in args[1:]:
                    y = join(y, image[child])
                image[k] = y
            else:
                image[k] = power(*args)
            assert len(terms[image[k]]) == self.length[k]
        return terms[image[root]]


def check(text, trials):
    parser = Parse(len(text))
    full = list(parser.levels(text))
    root = full[-1][1][0]
    m = max(1, isqrt(len(text) // 2))
    assert parser.binary(root, m) == text
    tested = 0
    rng = Random(5503)
    data = [dict(zip(pos, row + [None])) for pos, row, _ in full]
    for _ in range(trials):
        start = rng.randrange(len(text) // 2)
        stop = rng.randrange(max(start + 1, len(text) // 2), len(text) + 1)
        for t, (pos, row, buffer) in enumerate(parser.levels(text[start:stop])):
            if 2 * buffer >= stop - start:
                break
            inner = [p for p in pos if buffer <= p <= stop - start - buffer]
            outer = [p - start for p in data[t] if start + buffer <= p <= stop - buffer]
            assert inner == outer
            labels = dict(zip(pos, row))
            assert all(labels[p] == data[t][start + p] for p in inner[:-1])
            tested += 1
    return tested


def main():
    for n in range(1, 10):
        for s in product(range(2), repeat=n):
            check(bytes(s), 0)
    print("binary=1022")
    a = sparse(8192, 2, 2)
    b = sparse(16384, 3, 4)
    rng = Random(1709)
    texts = [a, b, bytes(rng.randrange(3) for _ in range(8192)),
             b"a" * 2400 + b"ab" * 800 + b"b" * 2600 + b"abcabaa" * 300,
             bytes(range(32)) * 256]
    print("agreement", [check(x, 24) for x in texts])


if __name__ == "__main__":
    main()
