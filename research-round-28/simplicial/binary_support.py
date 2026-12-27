"""Check simultaneous extra queries on shifted words, without fitting a map."""

from math import gcd, lcm
from random import Random

from observation import arbitrary, completion


def rotations(w, length):
    return [w[j:]+w[:j] for j in range(length)]


def words(a, sizes, rng):
    result = rotations([0]*(a-1)+[1], a)
    for b in sizes:
        y = [rng.randrange(2) for _ in range(b)]
        if rng.randrange(5) and gcd(a, 2*b) == 1:
            # Delay the first simultaneous ones as far as possible.
            for k in range(b):
                t = a-1+k*a
                y[t % b] = t//b % 2
        result += rotations(y+[1-x for x in y], b)
    return result


def support(x, y, limit=None):
    k, m = len(x), len(y)
    runs = lcm(k, m)
    mask = 0
    for t in range(runs if limit is None else min(runs, limit)):
        mask |= 1 << (2*x[t % k]+y[t % m])
        if mask == 15:
            break
    return mask


def inspect(a, cols, depth):
    n = len(cols)
    full = [[support(x, y) for y in cols] for x in cols]
    seen = [[support(x, y, depth) for y in cols] for x in cols]
    extra, largest = [], 0
    for i in range(a):
        need = {}
        for j in range(a, n):
            for bit in range(4):
                if (full[i][j] ^ seen[i][j]) >> bit & 1:
                    u, v = divmod(bit, 2)
                    assert need.get(i, u) == u and need.get(j, v) == v
                    need[i], need[j] = u, v
        if not need:
            continue
        largest = max(largest, len(need))
        assert all(full[i][j] >> (2*u+v) & 1
                   for i, u in need.items() for j, v in need.items())
        extra.append(completion(need, full))
    for x in extra:
        for i in range(n):
            for j in range(n):
                seen[i][j] |= 1 << (2*((x >> i) & 1)+((x >> j) & 1))
    assert seen == full
    assert n < 11 or depth+len(extra) <= arbitrary(n)
    return len(extra), largest


def main():
    rng = Random(28)
    count = total = peak = 0
    for n in range(7, 33):
        for a in range(3, n-2, 2):
            q = n-a
            sizes = [(q,), (q//2, q-q//2), (q//3, q//3, q-2*(q//3))]
            depth = max(2*n, a*a//4)
            for parts in sizes:
                if max(a*(b+1) for b in parts) <= depth:
                    continue
                for _ in range(8):
                    tests, p = inspect(a, words(a, parts, rng), depth)
                    count += 1
                    total += tests
                    peak = max(peak, p)
    print("signed words", count, "extra", total, "peak", peak)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
