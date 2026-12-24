"""Play certificates for the exact second budget on dense fork boards.

The core contains a planted independent set I. Its complement is covered
by five cliques, and every point of the complement sees at least six
members of I. Thus I is the unique maximum independent set.
"""
from random import Random


def fib(j):
    a, b = 0, 1
    for _ in range(j):
        a, b = b, a+b
    return a


def requests(length):
    # d is 0, the arms are -1,-2 and -3,-4. Positions on the path
    # are numbered 1..length. The core starts at length+1.
    board = set(range(-4, length+1))-{-1}
    out = []

    def move(i, j, k):
        assert i in board and j in board and k not in board and i != j
        board.remove(i)
        board.remove(j)
        board.add(k)
        out.append((i, j, k))

    def fill(i):
        if i in board:
            return
        if i == length:
            out.append("pair")
            board.add(i)
        else:
            fill(i+1)
            if i+1 == length:
                out.append("single")
                board.remove(i+1)
                board.add(i)
            else:
                fill(i+2)
                move(i+2, i+1, i)

    move(-3, 0, -1)
    move(2, 1, 0)
    move(-1, 0, 1)
    fill(2)
    move(2, 1, 0)
    for i in range(2, length+1, 2):
        fill(i)
    assert board == {-2, -4, 0} | set(range(2, length+1, 2))
    return out


def verify(length, c, excess):
    alpha = 30
    a = 2 if length % 2 else 0
    d = fib(length+1)+2-length % 2
    w = fib(length+2)+3-length % 2
    n = w+alpha+a+excess-c
    q = length+1
    core = set(range(q, q+n))
    ports = list(range(q, q+c))
    chosen = set(ports[:a]) | set(range(q+c, q+c+alpha-a))
    nonports = core-set(ports)-chosen
    assert len(chosen) == alpha and 2 <= c <= .52*n
    rng = Random(1000000*length+100*c+excess)
    bits = rng.randbytes(n*(n-1)//2)
    arms = [{0, -1}, {-1, -2}, {0, -3}, {-3, -4}]
    chosen_list = sorted(chosen)
    reserved = set(chosen_list[:6])

    def edge(u, v):
        if u > v:
            u, v = v, u
        if u == v:
            return False
        if v < q:
            return (0 <= u and v == u+1) or {u, v} in arms
        if u < q:
            return u == length and v < q+c
        if u in chosen and v in chosen:
            return False
        if u in reserved or v in reserved:
            return True
        if u not in chosen and v not in chosen and u % 5 == v % 5:
            return True
        i, j = u-q, v-q
        return bits[j*(j-1)//2+i] < 128

    # Fix the schedule in advance, without inspecting any edges.
    raw = requests(length)
    x, y = raw.count("pair"), raw.count("single")
    r = x+y-c+a
    assert (2*x+y, 3*x+2*y) == (d, w)
    assert r >= n/20 and len(nonports) == x+2*r+excess
    load = [0, 0]
    schedule = []
    used = 0
    for step in raw:
        if isinstance(step, tuple):
            schedule.append(("jump", step))
            continue
        if used < c:
            port = ports[used]
        else:
            k = (load[1] < load[0])
            port = ports[k]
            load[k] += 1+(step == "pair")
            schedule.append(("refill", port))
        schedule.append((step, port))
        used += 1
    for port in ports[:a]:
        schedule.append(("refill", port))
    assert abs(load[0]-load[1]) <= 2
    assert sum(load) <= min(2*r, x+r)

    live = set(range(-4, q+n))-{-1}

    def jump(u, v, z):
        assert len({u, v, z}) == 3 and edge(u, v) and edge(v, z)
        assert u in live and v in live and z not in live
        live.remove(u)
        live.remove(v)
        live.add(z)

    def ordinary(kind, arg):
        if kind == "jump":
            jump(*arg)
        else:
            assert kind == "single"
            jump(arg, length, length-1)

    def pair_to_hole(z):
        cand = [v for v in sorted(live & nonports) if edge(v, z)]
        u, v = next((u, v) for u in cand for v in cand if edge(u, v))
        jump(u, v, z)

    for i, (kind, arg) in enumerate(schedule):
        if kind == "pair":
            source = next(u for u in sorted(nonports) if edge(u, arg))
            jump(source, arg, length)
            break
        if kind == "refill":
            pair_to_hole(arg)
            break
        ordinary(kind, arg)
    for _ in range(excess):
        pair_to_hole(min(nonports-live))
    todo = schedule[i+1:]
    available = live & nonports
    roles = {}
    for i, (kind, arg) in enumerate(todo):
        if kind in ("pair", "refill"):
            roles.setdefault(arg, []).append(i)
    assigned = {}

    def take(port, candidates):
        needs = roles.get(port, [])
        assert len(candidates) >= len(needs)
        for i, v in zip(needs, candidates):
            assigned[i] = v
            available.remove(v)

    a0, a1 = ports[:2]
    neighbors0 = [u for u in available if edge(a0, u)]
    take(a0, sorted(neighbors0, key=lambda u: (edge(a1, u), u)))
    for port in ports[1:]:
        take(port, [u for u in sorted(available) if edge(port, u)])

    refill = [i for i, (kind, _) in enumerate(todo) if kind == "refill"]
    assert len(available) == len(refill)
    # Greedily match the two sets. For a blocked pair try a single swap.
    source = {}
    for i in refill:
        v = next((u for u in available if edge(u, assigned[i])), None)
        if v is None:
            j, v = next((j, u) for j in source for u in available
                        if edge(u, assigned[j]) and edge(source[j], assigned[i]))
            available.remove(v)
            source[i], source[j] = source[j], v
        else:
            available.remove(v)
            source[i] = v
    for i, (kind, arg) in enumerate(todo):
        if kind == "pair":
            jump(assigned[i], arg, length)
        elif kind == "refill":
            jump(source[i], assigned[i], arg)
        else:
            ordinary(kind, arg)
    assert live == chosen | {-2, -4, 0} | set(range(2, length+1, 2))
    assert all(not edge(u, v) for u in live for v in live)
    assert len(live) == alpha+3+length//2
    # With zero excess every port outside I gives a distinct loss edge:
    # deleting it leaves the unique core maximum and violates the second
    # necessary bound by one.
    return c-a if excess == 0 else 0


def main():
    trials = 0
    maximum = 0
    for length in (14, 15, 16):
        w = fib(length+2)+3-length % 2
        for c in (2, w//7, w//3):
            for excess in (0, 3, 7):
                maximum = max(maximum, verify(length, c, excess))
                trials += 1
    print("prescribed plays:", trials, "largest certified multiplicity:", maximum)


if __name__ == "__main__":
    main()
