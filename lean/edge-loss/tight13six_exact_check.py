"""Replay higher targets of the six-vertices-per-loss family on cliques."""
from tight13six_check import edges, fib, optimal


def need(length, extra):
    leaps = 2*extra-1
    return (fib(length+2)+1+length % 2+leaps*fib(length+4),
            fib(length+3)+2+length % 2+leaps*fib(length+5))


def verify(k, length, extra, n, c):
    core_start = 6*k+length
    graph = edges(k, length, n, c)
    live = set(range(len(graph)))-{5}
    core = set(range(core_start, core_start+n))
    ports = set(range(core_start, core_start+c))
    others = core-ports
    d, w = need(length, extra)
    pairs, singles = 2*d-w, 2*w-3*d
    deficit = max(0, w-d-c)
    residue = n-d-deficit
    split = min(pairs, len(others)-int(residue == 1)) if others else 0
    used = [0, 0]

    def jump(x, y, z):
        assert x in graph[y] and z in graph[y] and x != z
        assert x in live and y in live and z not in live
        live.remove(x)
        live.remove(y)
        live.add(z)

    def port():
        if not live & ports:
            x, y = sorted(live & others)[:2]
            jump(x, y, min(ports))
        return min(live & ports)

    def fill(j):
        if j in live:
            return
        if j == core_start-1:
            y = port()
            group = others if used[0] < split else ports
            jump(min((live & group)-{y}), y, j)
            used[0] += 1
        else:
            fill(j+1)
            if j == core_start-2:
                x = port()
                used[1] += 1
            else:
                fill(j+2)
                x = j+2
            jump(x, j+1, j)

    t = 6*k

    def cycle():
        fill(t)
        if length == 1:
            v = port()
            used[1] += 1
        else:
            fill(t+1)
            v = t+1
        jump(v, t, 1)
        fill(t)
        jump(t, 1, 0)

    for i in range(6+6*extra, t, 6):
        jump(i+1, i, 5)
        jump(i+3, 5, i)
        jump(i+5, i+4, i+3)
    jump(7, 6, 5)
    jump(0, 5, 6)
    jump(t, 1, 0)
    jump(3, 2, 1)
    jump(10, 9, 5)
    jump(0, 5, 9)
    fill(t)
    jump(t, 1, 2)
    for i in range(12, 6+6*extra, 3):
        cycle()
        jump(i+1, i, 5)
        jump(0, 5, i)
    cycle()
    for j in range(t, core_start, 2):
        fill(j)
    assert used == [pairs, singles]
    assert 1 <= residue == len(live & core)
    target = min(others-live) if others and residue >= 2 else None
    while len(live & core) >= 2:
        x, y = sorted(live & core)[:2]
        z = target if target and len(live & core) == 2 else min(core-live-{target})
        jump(x, y, z)
    assert all(graph[x].isdisjoint(live) for x in live)
    assert len(live) == 3*k+extra+(length+1)//2+1


def main():
    replays = 0
    for k in range(2, 8):
        for extra in range(1, k):
            for length in range(1, 7):
                d, w = need(length, extra)
                for n in (d+1, d+2, w, w+1):
                    ports = {n} if length % 2 == 0 else {max(1, w+1-n), w-d, n-1}
                    for c in sorted(ports):
                        verify(k, length, extra, n, c)
                        replays += 1
    print('prescribed plays:', replays)
    total = 0
    for n, c, expected in ((9, 6, 8), (10, 4, 8), (10, 5, 9), (11, 4, 9)):
        answer, count = optimal(1, n, c)
        assert answer == expected, (n, c, answer)
        total += count
    print('all-move search: 4 boards,', total, 'positions')


if __name__ == '__main__':
    main()
