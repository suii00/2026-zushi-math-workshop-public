"""Replay legal pegs on one-subdivisions of K_{r,t} minus a matching."""

def replay(r, t, deleted):
    p = list(range(r))
    q = list(range(r, r + t))
    edges = {(a, b): (a, b) for a in p for b in q if a != b-r or a >= deleted}
    cells = set(p) | set(q) | set(edges)
    path = [q[0]]
    for i in range(r):
        path.append(p[(i+2) % r])
        if i+1 < t:
            path.append(q[i+1])

    def cell(a, b):
        return edges[min(a, b), max(a, b)]

    def incident(vertex):
        return sorted(edge for edge in edges if vertex in edge)

    trail = [cell(a, b) for a, b in zip(path, path[1:])]
    entry = next(e for e in incident(path[0]) if e not in (trail[0],))
    exit_edge = next(e for e in incident(path[-1]) if e not in (trail[-1], entry))
    pegs = cells - {entry}

    def adjacent(a, b):
        return (isinstance(a, tuple) and b in a) or (isinstance(b, tuple) and a in b)

    def move(a, b, c):
        assert a != c and adjacent(a,b) and adjacent(b,c)
        assert a in pegs and b in pegs and c not in pegs
        pegs.difference_update((a,b))
        pegs.add(c)

    vacancy = entry
    for vertex, destination in zip(path, trail+[exit_edge]):
        move(destination, vertex, vacancy)
        vacancy = destination
    others = q[r+1:]
    for i in range(0, len(others), 2):
        x = others[i]
        target = cell(p[0], x)
        move(x, target, p[0])
        if i+1 < len(others):
            z = others[i+1]
            second = cell(p[0], z)
            move(second, p[0], target)
            move(cell(p[1],z), z, second)
        else:
            donor = next(e for e in incident(p[0]) if e[1] in path and e in pegs)
            move(donor, p[0], target)
    assert pegs <= set(edges)
    assert len(pegs) == len(edges) - (t-r+2)//2
    return len(pegs)


if __name__ == '__main__':
    checked = 0
    for r in range(4, 13):
        for t in range(r, r+13):
            for removed in range(r+1):
                replay(r, t, removed)
                checked += 1
    print('passed', checked, 'legal constructions; r=4..12, t=r..r+12, matching sizes 0..r')
    print('K_{4,8} minus a perfect matching on the 4-side:', replay(4, 8, 4), 'terminal pegs of alpha 28')
