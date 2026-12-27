"""Direct one-hole reachability. No duality or tree reduction."""
from itertools import combinations, product


def graph(sizes, extra):
    parts, edges = [], set()
    n = 0
    for k in sizes:
        block = tuple(range(n, n+k))
        parts.append(block)
        edges.update(combinations(block, 2))
        n += k
    edges.update(extra)
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    moves = [(1 << i | 1 << j, 1 << k)
             for j in range(n) for i in adj[j] for k in adj[j] if i != k]
    return parts, edges, moves


def reachable(n, moves, h):
    start = (1 << n)-1-(1 << h)
    seen, todo = {start}, [start]
    while todo:
        m = todo.pop()
        for p, q in moves:
            if m & (p | q) == p:
                result = m-p+q
                if result not in seen:
                    seen.add(result)
                    todo.append(result)
    return seen


def examine(label, sizes, extra):
    parts, edges, moves = graph(sizes, extra)
    n = sum(sizes)
    possible = [[sum(1 << i for i in sub) for k in range(len(b)-2)
                 for sub in combinations(b, k)] for b in parts]
    targets = {sum(choice) for choice in product(*possible)}-{0}
    all_sets = {m for m in range(1, 1 << n)
                if all(not (m >> i & m >> j & 1) for i, j in edges)}
    assert all_sets <= targets
    alpha = max(m.bit_count() for m in all_sets)
    for h in range(n):
        assert targets <= reachable(n, moves, h)
    print(label, n, alpha, len(all_sets), len(targets), n*len(targets), flush=True)


def limits():
    m4 = graph((4,), [])[2]
    m5 = graph((5,), [])[2]
    a = reachable(4, m4, 0)
    b = reachable(5, m5, 0)
    assert 1 not in a and 2 in a
    assert 0b11100 not in b and 0b11001 in b
    print('K4 and K5 obstructions checked')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    limits()
    examine('bridge', (5, 5), [(0, 5)])
    examine('unequal', (5, 7), [(0, 5)])
    examine('same', (5, 5, 5), [(0, 5), (5, 10)])
    examine('different', (5, 5, 5), [(0, 5), (6, 10)])
    dense = [(i, j) for i in range(5) for j in range(5, 10)]
    examine('no transversal', (5, 5, 5), dense+[(8, 10)])
