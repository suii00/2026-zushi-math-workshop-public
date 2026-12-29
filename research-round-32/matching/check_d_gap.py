"""Replay both DGap constructions. Directly optimize the three smallest boards."""


def build(s, extended):
    # The root x and its neighbour z are vertices 0 and 1.
    graph = [{1}, {0}]
    target = {0}
    matching = [(0, 1)]

    def child(v):
        u = len(graph)
        graph.append({v})
        graph[v].add(u)
        return u

    def pair(v):
        a = child(v)
        b = child(a)
        target.add(b)
        matching.append((a, b))
        return a, b

    first, second = pair(1), pair(1)
    p = child(1)
    w = child(p)
    target.add(p)
    matching.append((p, w))
    if extended:
        assert s >= 4 and s % 2 == 0
        t = child(w)
        left, right = pair(w), pair(w)
    else:
        t = w
    squares = []
    for _ in range(s):
        a = child(t)
        for i in range(4):
            child(a+i)
        graph[a+1].add(a+4)
        graph[a+4].add(a+1)
        squares.append(a)
        target.update((a, a+2, a+4))
        matching.extend(((a+1, a+2), (a+3, a+4)))
    if extended:
        matching.append((t, squares[0]))
    assert len(graph) == (13 if extended else 8) + 5*s
    assert len(target) == (6 if extended else 4) + 3*s
    assert all(not graph[v] & target for v in target)
    if extended or not s:
        alt = (target - {0, p}) | {1, w}
        assert len(alt) == len(target) and all(not graph[v] & alt for v in alt)
    assert all(v in graph[u] for u, v in matching)
    assert len({v for e in matching for v in e}) == 2*len(matching)
    assert len(matching) + len(target) == len(graph)

    moves = []

    def jump(a, b, c):
        moves.append((a, b, c))

    def send(a, dest):
        jump(a, t, dest)
        jump(a+2, a+1, a)
        jump(a+4, a+3, a+2)

    def pairs(i):
        for a, b in zip(squares[i::2], squares[i+1::2], strict=True):
            jump(a+1, a, t)
            jump(a+3, a+2, a+1)
            jump(a+1, a+4, a+3)
            send(b, a)

    if extended or s % 2:
        jump(p, 1, 0)
        if extended:
            jump(left[0], w, p)
            send(squares[0], w)
            a = squares[1]
            jump(a+1, a, t)
            jump(a+3, a+2, a+1)
            send(squares[2], a)
            jump(a, a+1, a+2)
            jump(right[0], w, t)
            send(squares[3], a)
            pairs(4)
        else:
            send(squares[0], p)
            pairs(1)
        jump(first[1], first[0], 1)
        jump(second[0], 1, first[0])
    else:
        jump(first[0], 1, 0)
        jump(w, p, 1)
        pairs(0)
        jump(second[0], 1, p)

    for start in ("D", "UCL"):
        occupied = set(range(len(graph)))
        for op in start:
            if op == "C":
                assert 0 not in occupied
                occupied.add(0)
            else:
                occupied.remove(0)
                if op == "U":
                    occupied.remove(1)
                elif op == "L":
                    assert 1 not in occupied
                    occupied.add(1)
                else:
                    assert op == "D"
        for a, b, c in moves:
            assert a in graph[b] and c in graph[b] and a != c
            assert a in occupied and b in occupied and c not in occupied
            occupied.symmetric_difference_update((a, b, c))
        assert all(not graph[v] & occupied for v in occupied)
        assert len(moves) + len(start) - start.count("C") == len(target) + (start == "UCL")
    return graph


def cost(graph, allow_d):
    n = len(graph)
    full = (1 << n)-1
    triples = [(1 << a, 1 << b, 1 << c)
               for b in range(n) for a in graph[b] for c in graph[b] if a != c]
    edges = [(1 << a) | (1 << b) for a in range(n) for b in graph[a] if a < b]
    layer = {full}
    seen = set()
    for h in range(n+1):
        layer |= {p | 1 for p in layer}
        layer -= seen
        seen |= layer
        after = set()
        for p in layer:
            if not any(p & e == e for e in edges):
                return h
            if p & 1:
                if allow_d:
                    after.add(p-1)
                after.add(p ^ 3)  # U or L at the sole neighbour of 0.
            for a, b, c in triples:
                if p & a and p & b and not p & c:
                    after.add(p ^ a ^ b ^ c)
        layer = after
    raise AssertionError("No terminal within the claimed range")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    count = 0
    for s in range(17):
        graph = build(s, False)
        count += 1
        if s <= 2:
            m, minus = cost(graph, True), cost(graph, False)
            assert (m, minus) == (4+3*s, 5+3*s)
            print(len(graph), m, minus)
        if s >= 4 and s % 2 == 0:
            build(s, True)
            count += 1
    print("boards", count, "replays", 2*count)
