"""Exhaustive and extremal tests for monotone nonexpansive Boolean maps."""


import math


def height(f, x):
    first = {}
    while x not in first:
        first[x] = len(first)
        x = f(x)
    return first[x]


def maps(n, conserve):
    # Choose images in inclusion order. Monotonicity and distance <= 1
    # on each cover are equivalent to the two global conditions.
    table = [None]*(1 << n)
    upper = (1 << n)-1
    choices = []
    for x in range(1 << n):
        out = [x | (1 << i) for i in range(n) if not x >> i & 1]
        if not conserve:
            out.append(x)
        choices.append(sum(1 << y for y in out))

    def fill(x):
        if x > upper:
            yield table
            return
        options = 1 if not x and conserve else (1 << (1 << n))-1
        prev = x
        while prev:
            options &= choices[table[x ^ (prev & -prev)]]
            prev &= prev-1
        while options:
            table[x] = (options & -options).bit_length()-1
            yield from fill(x+1)
            options &= options-1

    yield from fill(0)


def exhaustive(n, conserve):
    num = 0
    peak = [0]*(n+1)
    for table in maps(n, conserve):
        num += 1
        for x in range(1 << n):
            k = x.bit_count()
            steps = height(table.__getitem__, x)
            bound = k*(n-k) if conserve else max(n, n*n//4)
            assert steps <= bound
            peak[k] = max(peak[k], steps)
    print('dimension conserved maps maxima', n, int(conserve), num, peak)


def shift(n):
    return lambda x: x >> 1


def delay(a, b):
    # The first a bits and the next b bits rotate separately.
    def rotate(bits, k):
        return ((bits << 1) & ((1 << k)-1)) | (bits >> (k-1))

    def step(x):
        first = rotate(x & ((1 << a)-1), a)
        second = rotate(x >> a, b)
        if second & 1 and not first & 1:
            first |= 1
            second ^= 1
        return first | (second << a)

    return step


def examples():
    for n in range(1, 101):
        assert height(shift(n), (1 << n)-1) == n
    pairs = 0
    for a in range(1, 51):
        for b in range(1, 51):
            x = (1 << a)-2 + (1 << a)
            assert x.bit_count() == a
            assert height(delay(a, b), x) == math.lcm(a, b)
            pairs += 1
    print('shifts and two-cycle comparisons', 100, pairs)


if __name__ == '__main__':
    for n in range(1, 5):
        exhaustive(n, True)
    for n in range(1, 4):
        exhaustive(n, False)
    examples()
