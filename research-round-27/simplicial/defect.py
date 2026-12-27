"""Small unrestricted symmetric matchings, Python 3.12. Bit zero allows a loop."""
from itertools import product, combinations


def step(state, rule, b):
    # occupied denotes partners of earlier vertices, relative to this row.
    occupied = {i for i in range(b) if state & (1 << i)}
    if 0 in occupied:
        status, edge = 'paired', None
    else:
        edge = next((i for i in range(b+1)
                     if rule & (1 << i) and i not in occupied), None)
        status = 'alone' if edge is None else 'loop' if edge == 0 else 'paired'
        if edge is not None:
            occupied.add(edge)
    after = sum(1 << (i-1) for i in occupied if i)
    return status, edge, after


def local(b):
    states = range(1 << b)
    total = 0
    for rule in range(1 << (b+1)):
        moves = [step(s, rule, b) for s in states]
        for x, y in combinations(states, 2):
            status, edge, a = moves[x]
            other, edge2, c = moves[y]
            diff, new = x ^ y, (a ^ c) << 1
            assert diff.bit_count() >= new.bit_count() + (status != other)
            if diff.bit_count() == new.bit_count():
                if edge == edge2:
                    assert diff == new
                else:
                    left, right = diff & ~new, new & ~diff
                    assert left.bit_count() == right.bit_count() == 1
                    assert left < right
            total += 1
    return total


def cycles(b, p):
    states = range(1 << b)
    total = 0
    for rules in product(range(1 << (b+1)), repeat=p):
        words = {}
        for start in states:
            x = start
            status, edges = [], []
            for rule in rules:
                s, e, x = step(x, rule, b)
                status.append(s)
                edges.append(e)
            words[start] = (x, status, edges)
        visited = set()
        for start in states:
            if start in visited:
                continue
            path = []
            x = start
            while x not in visited:
                visited.add(x)
                path.append(x)
                x = words[x][0]
            if x not in path:
                continue
            loop = path[path.index(x):]
            distance = (loop[0] ^ loop[1 % len(loop)]).bit_count()
            changed = []
            for z in loop:
                y, status, edges = words[z]
                assert (z ^ y).bit_count() == distance
                assert status == words[y][1]
                assert status.count('paired') % 2 == distance % 2
                changed.extend(i != j for i, j in zip(edges, words[y][2]))
            if distance % 2:
                assert len(loop) % 2 == 0
            for i in range(len(changed)):
                assert sum(changed[(i+j) % len(changed)] for j in range(b)) >= distance
            total += 1
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('local pairs', sum(local(b) for b in range(1, 7)))
    print('cycles', sum(cycles(b, p) for b in range(1, 4) for p in range(1, 4)))
    x, path = 0, []
    while x not in path:
        path.append(x)
        x = step(x, 8, 3)[2]
    assert path == [0, 4, 6, 7, 3, 1] and x == 0
    print('single distance three:', path)
