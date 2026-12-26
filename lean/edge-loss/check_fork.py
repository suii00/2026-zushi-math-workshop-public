"""Check the five-vertex path with an attached arm, with and without a shortcut."""
from functools import cache
from itertools import permutations

if not __debug__:
    raise RuntimeError("Enable assertions before running these checks.")


def fork(length, size, ports, shortcut):
    # The centre d is 0. The two arms are 1,2 and 3,4.
    line = list(range(5, 5+length))
    core = list(range(5+length, 5+length+size))
    near = core[:ports]
    adj = [set() for _ in range(5+length+size)]

    def link(x, y):
        adj[x].add(y)
        adj[y].add(x)

    for x, y in [(0, 1), (1, 2), (0, 3), (3, 4)]:
        link(x, y)
    for x, y in zip([0]+line, line):
        link(x, y)
    for x in near:
        link(x, line[-1])
    for x, y in permutations(core, 2):
        if x < y:
            link(x, y)
    if shortcut:
        link(0, near[0])
    return adj


def optimum(adj):
    full = (1 << len(adj)) - 1
    jumps = [(1 << x | 1 << y, 1 << z)
             for y, row in enumerate(adj) for x, z in permutations(row, 2)]

    @cache
    def value(p):
        best = 0
        for mask, dest in jumps:
            if (p & mask) == mask and not (p & dest):
                best = max(best, value(p ^ mask ^ dest))
        return best or p.bit_count()

    result = max(value(full ^ (1 << i)) for i in range(len(adj)))
    count = value.cache_info().currsize
    value.cache_clear()
    return result, count


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a


def test():
    total = cases = 0
    for length in [2, 3, 4, 5]:
        for size in range(3, 17-5-length):
            candidates = [size] if length % 2 else range(1, size)
            for ports in candidates:
                v, n = optimum(fork(length, size, ports, False))
                w, m = optimum(fork(length, size, ports, True))
                total += n+m
                target = 4 + length//2
                one = size >= fib(length+1)+3-(length % 2)
                two = size+ports >= fib(length+2)+4
                print(length,size,ports,target,v,w,one,two,flush=True)
                assert v == target - (not (one and two))
                # The large-core construction can fail on a triangle.
                # These two even lengths miss the target for both port counts.
                shortfall = int(size == 3 and length % 2 == 0)
                assert w == target - shortfall
                cases += 1
    assert (cases, total) == (65, 2898672)
    print("pairs:", cases, "positions:", total)


if __name__ == "__main__":
    test()
