"""Direct breadth-first minimum to any independent set in JointRepair.md.

The arm order and the order of common neighbors inside each arm are immaterial.
No potential and no upper-bound strategy are used.
"""


def distance(k, m):
    width = m+2
    # y, g, u, then blocks (z, h, common neighbors).
    adj = [0]*(3+k*width)

    def edge(a, b):
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    edge(0, 1)
    edge(1, 2)
    start = 2
    blocks = range(3, len(adj), width)
    for i in blocks:
        edge(0, i)
        edge(2, i+1)
        start |= 1 << i
        for j in range(i+2, i+width):
            edge(i, j)
            edge(i+1, j)
            start |= 1 << j
    ends = [(1 << i | 1 << j, adj[i] | adj[j])
            for i in range(len(adj)) for j in range(i)
            if adj[i] >> j & 1]
    mask = (1 << m)-1

    def canonical(state):
        arms = sorted((state >> i & 3) |
                      (((1 << (state >> (i+2) & mask).bit_count())-1) << 2)
                      for i in blocks)
        return (state & 7) | sum(a << i for i, a in zip(blocks, arms))

    layer = {start}
    examined = 0
    for steps in range(start.bit_count()+1):
        following = set()
        examined += len(layer)
        for state in layer:
            independent = True
            for pair, dest in ends:
                if pair & state != pair:
                    continue
                independent = False
                empty = dest & ~state
                while empty:
                    bit = empty & -empty
                    following.add(canonical(state ^ pair ^ bit))
                    empty -= bit
            if independent:
                return steps, examined
        layer = following
    raise AssertionError("no independent configuration")


if __name__ == "__main__":
    for m, count in ((3, 7), (4, 5), (5, 4), (2, 6)):
        values = [distance(k, m) for k in range(1, count+1)]
        if m >= 3 and any(v[0] != (4*k+2)//3
                          for k, v in enumerate(values, 1)):
            raise AssertionError(values)
        print("m", m, "distances", [v[0] for v in values],
              "states through final layers", sum(v[1] for v in values))
