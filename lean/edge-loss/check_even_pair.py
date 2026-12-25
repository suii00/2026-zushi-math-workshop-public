"""Two loss edges at an even path length, with both entrances forced."""
from functools import cache
from itertools import combinations


N = 19
V = set(range(N))
TARGET = {0, 2, 4, 6, 8, 9, 10, 11}
PAIR = {(7, 8), (7, 9)}


def require(ok):
    if not ok:
        raise ValueError("failed even-path check")


def graph():
    edges = set(combinations(range(12, 19), 2))
    edges.update((i, i+1) for i in range(4))
    edges.update({(2, 5), (5, 6), (6, 7)} | PAIR)
    edges.update((8, i) for i in range(12, 15))
    edges.update((9, i) for i in range(16, 19))
    edges.update((k, i) for k in (10, 11) for i in range(12, 19))
    return edges


def connected(edges):
    seen = {0}
    while True:
        more = {v for e in edges if seen.intersection(e) for v in e}
        if more <= seen:
            return seen == V
        seen.update(more)


def unique_maximum(edges):
    # Two distinct eight-sets would also occur in any larger independent set.
    sets = [set(s) for s in combinations(range(N), len(TARGET))
            if not edges.intersection(combinations(s, 2))]
    require(sets == [TARGET])


def reach(edges, target):
    neighbors = [set() for _ in range(N)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    jumps = [[((1 << x) | (1 << y), x, y)
              for y in sorted(neighbors[z])
              for x in sorted(neighbors[y] - {z})] for z in range(N)]

    @cache
    def undo(mask):
        if mask.bit_count() == N-1:
            return ()
        for z in range(N):
            if not mask >> z & 1:
                continue
            for pair, x, y in jumps[z]:
                if not pair & mask:
                    path = undo(mask ^ pair ^ (1 << z))
                    if path is not None:
                        return path + ((x, y, z),)
        return None

    path = undo(sum(1 << x for x in target))
    undo.cache_clear()
    if path is None:
        return False
    pegs = V - {path[0][2]}
    for x, y, z in path:
        require(len({x, y, z}) == 3 and y in neighbors[x] and z in neighbors[y])
        require({x, y} <= pegs and z not in pegs)
        pegs = (pegs - {x, y}) | {z}
    require(pegs == target and all(not pegs.issuperset(e) for e in edges))
    return True


def main():
    edges = graph()
    unique_maximum(edges)
    require(connected(edges) and reach(edges, TARGET))
    losses, kept, bridges = set(), 0, 0
    for e in sorted(edges):
        h = edges - {e}
        if not connected(h):
            bridges += 1
        elif reach(h, TARGET):
            kept += 1
        else:
            unique_maximum(h)
            require(reach(h, TARGET - {0}))
            losses.add(e)
    require(losses == PAIR and kept == 41 and bridges == 7)
    print(f"n={N} F=8 losses={sorted(losses)} after=7 kept={kept} bridges={bridges}")


if __name__ == "__main__":
    main()
