"""Count connected graphs by inversion on partitions of required components."""
from math import comb, factorial


def partition(blocks):
    if not blocks:
        yield ()
        return
    u, v = blocks[0]
    for rest in partition(blocks[1:]):
        yield ((u, v),) + rest
        for i, (x, y) in enumerate(rest):
            yield rest[:i] + ((x+u, y+v),) + rest[i+1:]


def possible(block):
    u, v = block
    return u*v + comb(v, 2)


for n in (12, 13, 14):
    for j, head in [(0, (2, 2)), (2, (3, 3)), (6, (2, 3))]:
        if n == 12 and j == 6:
            continue
        x, y = head
        blocks = [head] + [(1, 1)]*(6-x) + [(0, 1)]*(n-12+x-y)
        forced = n - len(blocks)
        result = 0
        for p in partition(blocks):
            k = len(p)-1
            options = sum(map(possible, p)) - forced
            assert options >= 0
            result += (-1)**k * factorial(k) * (1 << options)
        m = possible((6, n-6)) - forced
        print("count", n, j, m, (1 << m) - result, result)
