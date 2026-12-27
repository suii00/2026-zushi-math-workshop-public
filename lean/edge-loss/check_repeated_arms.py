"""Build the jump sequences of RepeatedArms.md and replay on the original graph."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import lcm
from arm_prices import bits, dual, named, primal, report


def balance(arm, rows, weights):
    count = 2*lcm(*(p.denominator for p in weights.values()))
    changes = sum((c-a)*int(count*t) for (c, a, b), t in weights.items())//2
    extra = sum((c-b)*int(count*t) for (c, a, b), t in weights.items())//2
    assert min(extra, changes) >= 0
    words = []
    for triple, t in weights.items():
        for _ in range(int(count*t)):
            s = arm.full
            w = []
            for m in rows[triple]:
                if m[0] == 'D' and changes:
                    _, a = m
                    b = next(bits(arm.adj[a]))
                    u, c, l = ('U', a, b), ('C', a), ('L', a, b)
                    w.extend([u, c, l] if s & b else [l, c, u])
                    changes -= 1
                else:
                    w.append(m)
                s, = [t for t, da, db, y in arm.moves(s) if m == y]
            words.append(w)
    assert changes == 0
    a = next(bits(arm.ports))
    words[0][:0] = [('D', a), ('C', a)]*extra
    return words


def schedule(arm, words, num):
    # A vertex is (copy number, local bit), except for the centre None.
    cells = defaultdict(list)
    for h, w in enumerate(words):
        for j, m in enumerate(w):
            cells[m[0]].append((h, j, m))
    assert len(cells['D']) == len(cells['C'])
    pairs = list(zip(cells['D'], cells['C']))
    exports = [(x,) for x in cells['L']]+pairs
    assert len(cells['U']) == len(exports)
    order = [(x,) for x in cells['O']]
    for u, e in zip(cells['U'], exports):
        order.extend(((u,), e))
    chosen = next(bits(arm.ports))
    other = next(bits(arm.adj[chosen]))
    used, empty = 0, 0
    main = num*len(words)
    before, run = [], []

    def fresh():
        nonlocal used
        used += 1
        return (main+used-1, chosen)

    def receiver():
        nonlocal empty
        q = fresh()
        v = fresh()
        before.extend([((q[0], other), q, None), (v, None, q)])
        empty += 1
        return v

    for clock in range(num+max(map(len, words))-1):
        for group in order:
            moves = []
            for h, j, move in group:
                k = clock-j
                if 0 <= k < num:
                    copy = k*len(words)+h
                    moves.append(tuple((copy, b) for b in move[1:]))
                else:
                    moves.append(())
            if len(moves) == 2:
                (a,), (c,) = moves[0] or (fresh(),), moves[1] or (receiver(),)
                run.append((a, None, c))
            elif group[0][2][0] == 'O':
                if moves[0]:
                    run.append(moves[0])
            elif group[0][2][0] == 'U':
                if moves[0]:
                    a, b = moves[0]
                else:
                    a = fresh()
                    b = a[0], other
                run.append((b, a, None))
            elif moves[0]:
                a, b = moves[0]
                run.append((None, a, b))
            else:
                run.append((fresh(), None, receiver()))

    # Replay from the sole hole at the centre. Do not call arm.moves here.
    def edge(i, j):
        if i is None:
            return j[1] & arm.ports
        if j is None:
            return i[1] & arm.ports
        return i[0] == j[0] and arm.adj[i[1]] & j[1]
    occupied = {(i, a) for i in range(main+used) for a in bits(arm.full)}
    for a, b, c in before+run:
        assert len({a, b, c}) == 3 and edge(a, b) and edge(b, c)
        assert a in occupied and b in occupied and c not in occupied
        occupied -= {a, b}
        occupied.add(c)
    assert None not in occupied
    totals = Counter()
    for i, a in occupied:
        if i < main:
            assert not totals[i] & arm.adj[a]
            totals[i] |= a
    return used, empty, len(before+run), sum(v.bit_count() for v in totals.values())


def examples():
    for spec, ports, value in (
        ('ab ac', 'a', Q(4, 3)), ('ab ac', 'bc', Q(4, 3)),
        ('ab ac ad', 'bcd', Q(3, 2)), ('ab bc cd', 'a', Q(9, 4)),
        ('ab bc cd ad', 'a', Q(12, 5)), ('ab bc cd de be', 'a', 3),
        ('ab bc cd de ef fg', 'a', Q(35, 9))):
        arm, rows, weights = report(spec, ports)
        words = balance(arm, rows, weights)
        assert primal(rows)[0] == value == dual(rows)[0]
        if spec == 'ab bc cd':
            assert len(weights) == 3
            assert {r for r in rows if 4*r[0]+r[1]+3*r[2] == 18} == set(weights)
        old = None
        for n in (1, 3, 31):
            used, empty, jumps, pegs = schedule(arm, words, n)
            assert pegs == (arm.n-value)*len(words)*n
            assert old is None or old == (used, empty)
            old = used, empty
        print('batch', len(words), 'spares', used, 'jumps', jumps, 'main pegs', pegs)
    g = named('ab ac')
    # A D with a vacant neighbour (the first D below), plus an uncompensated D.
    branch = (('U', 1, 2), ('C', 1), ('D', 1))
    rows = {(2, 2, 2): branch, (1, 0, 2): (('D', 1),), (2, 2, 0): (('U', 1, 2),)}
    words = balance(g, rows, {k: Q(1, 3) for k in rows})
    assert any('LCU' in ''.join(z[0] for z in w) for w in words)
    assert words[0][0][0] == 'D'
    assert schedule(g, words, 5)[-1] == 40
    print('replacements checked')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    examples()
