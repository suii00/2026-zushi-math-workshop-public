"""An exact local lower bound for the gap between q_2 and a."""
from itertools import permutations

EDGES = [(0, 1), (0, 4), (1, 2), (1, 3), (4, 5), (5, 6), (5, 7)]
EDGES += [(i, 2 * i + j) for i in range(1, 8) for j in (6, 7)]
N = 22


def bit(i):
    return 1 << i


def local_moves():
    graph = [set() for _ in range(N)]
    for i, j in EDGES:
        graph[i].add(j)
        graph[j].add(i)
    # (holes consumed, holes produced, local cost)
    yield 1, 0, 0
    yield 0, 1, 1
    for i in graph[0]:
        yield bit(i), 1, 1
        yield 0, 1 | bit(i), 2
    for j in range(N):
        for i, k in permutations(graph[j], 2):
            yield bit(i), bit(j) | bit(k), 2


def witness(moves):
    path = [(0, 17, 2), (1, 0, 0), (16, 160, 2), (32, 17, 2),
            (1, 10, 2), (16, 96, 2), (2, 17, 2), (1, 6, 2)]
    holes = 0
    for i, j, cost in path:
        assert (i, j, cost) in moves
        assert holes & i == i and holes & j == 0
        holes = (holes ^ i) | j
    assert holes == 254
    assert sum(cost for i, j, cost in path) == 14
    assert path.count((1, 0, 0)) == 1


def check(moves, limit, expected):
    edges = [bit(i) | bit(j) for i, j in EDGES]
    distances = bytearray([limit + 1]) * (1 << N)
    distances[0] = 0
    buckets = [[] for _ in range(limit + 1)]
    buckets[0].append(0)
    best = [limit + 1, limit + 1]
    for cost, bucket in enumerate(buckets):
        settled = 0
        terminals = [0, 0]
        while bucket:
            holes = bucket.pop()
            if distances[holes] != cost:
                continue
            settled += 1
            if all(holes & e for e in edges):
                h = holes & 1
                terminals[h] += 1
                best[h] = min(best[h], cost)
            for i, j, w in moves:
                if holes & i != i or holes & j:
                    continue
                target = (holes ^ i) | j
                if cost + w < distances[target]:
                    distances[target] = cost + w
                    buckets[cost + w].append(target)
        print(cost, settled, *terminals)
    print("minimum", *best)
    assert best == expected


if __name__ == "__main__":
    moves = tuple(local_moves())
    witness(moves)
    check(moves, 15, [14, 15])
    print("count only two-output moves")
    check([(i, j, int(w == 2)) for i, j, w in moves], 6, [6, 6])
