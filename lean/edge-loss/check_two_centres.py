"""Finite reduction of TwoCentres.md, Python 3.12, standard library.

The arm code has low bit a, then b, c. A side code is x + 2 times
(score parity, or 2 before the first hole).
"""
from itertools import product
from pathlib import Path


def arm_checks():
    for special in (0, 1):
        w = [0, 2-special, 2, 3, 2, 4, 2-special, 3]
        assert w[7] == 3 and w[6] <= 2
        # Internal jumps on an arm, and jumps using y as one endpoint.
        assert w[6] >= w[1] and w[3] >= w[4]
        for c in (0, 4):
            assert w[c] + 1 <= w[c+3]
            assert w[c+2] <= w[c+1]+1
        # Across y, the departing a loses at least 1, the arriving a
        # gains at most 2, and y itself loses 1.
        assert all(1 <= w[z+1]-w[z] <= 2 for z in range(0, 8, 2))
        assert w[7]-w[6] == 1+special
        assert all(w[z] == 2*z.bit_count() for z in ([0, 2, 4] if special else [0, 1, 2, 4, 5]))


def steps(s, a, b):
    e, i, j, lock = s
    if not e:
        yield (1, i, j, 0), 1  # F
    elif not lock:
        yield (0, i, j, 0), 0  # E
    if e and i%2 != j%2:
        yield (0, i^1, j^1, lock), 0
    for side, code, weight in [(0, i, a), (1, j, b)]:
        def frame(centre, new, next_lock=lock):
            return ((centre, i, new, next_lock) if side
                    else (centre, new, j, next_lock))

        x = code%2
        fresh = code >= 4

        def parity(delta):
            return 2*((int(fresh or code >= 2)+delta)%2)

        if not fresh:
            yield frame(e, code^2), weight  # unit slack
        if x:
            if not e:
                yield frame(1, parity(-1)), weight  # yxe
            if not fresh:
                yield frame(e, parity(1)), -weight  # xya
                if e:
                    yield frame(0, parity(1)), -weight  # exy
            if e and not lock:
                yield frame(0, code-1, 0), -1  # R
        else:
            gain = -2-int(a == 2 and b == 1 and side and fresh)
            yield frame(e, parity(gain)+1), -weight*gain  # ayx
            if e:
                yield frame(0, code+1, 0), 1  # S


def table(a, b):
    sources = {(1, 5, 5, 0): -a-b, (0, 5, 5, 1): -a-b,
               (1, 5, 4, 1): -a-b, (1, 4, 5, 1): -a-b,
               (1, 5, 1, 1): -a, (1, 1, 5, 1): -b}
    d = sources.copy()
    for _ in range(144):
        old = d.copy()
        for s in old:
            for r, v in steps(s, a, b):
                d[r] = min(d.get(r, 10000), d[s]+v)
        if d == old:
            break

    for s, v in sources.items():
        assert d[s] <= v
    transitions = packed = 0
    for lock, e, i, j in product(range(2), range(2), range(6), range(6)):
        s = e, i, j, lock
        p = d.get(s, 20)
        assert 0 <= p+6 < 32
        packed |= (p+6) << (5*(lock*72 + e*36 + i*6 + j))
        for r, v in steps(s, a, b):
            assert d.get(r, 20) <= p+v
            transitions += 1
        if (a, b) == (2, 1):
            if j == 2 and i <= 1 and not e*i:
                assert p >= 4*(e+i)-7+2*(1-e)
        elif i <= 1 and j <= 1 and not e*(i+j):
            if a == 2:
                assert p >= 4*(e+i+j)-8
            elif not e:
                assert p >= 2*(i+j)-2

    source = Path(__file__).with_name('EdgeLoss') / 'TwoCentres.lean'
    assert hex(packed) in source.read_text(encoding='utf-8')
    print('weights', a, b, 'reached', len(d), 'arcs', transitions)


def replay(m, n, twice):
    # t is the external supply. Refill it between the two calls to S.
    edges = {('t', 'e')}
    for h, size in enumerate((m, n)):
        x, y = ('x', h), ('y', h)
        edges.update([('e', x), (x, y)])
        for z in range(size):
            a, b, c = ((v, h, z) for v in 'abc')
            edges.update([(y, a), (a, b), (b, c)])
    state = {t for edge in edges for t in edge} - {'e'}
    count = 0

    def jump(u, v, w):
        nonlocal count
        assert u != w and u in state and v in state and w not in state
        assert all((i, j) in edges or (j, i) in edges for i, j in [(u, v), (v, w)])
        count += 1
        state.difference_update([u, v])
        state.add(w)

    for h, size in enumerate((m, n)):
        x, y = ('x', h), ('y', h)
        if h == 0 or twice:
            jump(y, x, 'e')
        else:
            jump(x, 'e', ('x', 0))
            jump(('a', h, 0), y, x)
        for i in range(2, size, 2):
            jump(('b', h, i), ('a', h, i), y)
            jump(('a', h, i+1), y, ('a', h, i))
            jump(('c', h, i+1), ('b', h, i+1), ('a', h, i+1))
        if h == 0 or twice:
            jump(('b', h, 0), ('a', h, 0), y)
            jump(('a', h, 1), y, ('a', h, 0))
            jump(('c', h, 1), ('b', h, 1), ('a', h, 1))
        else:
            jump(('c', h, 0), ('b', h, 0), ('a', h, 0))
            jump(('b', h, 1), ('a', h, 1), y)
            jump(y, x, 'e')
        if h == 1 or twice:
            if h == 1 and twice:
                assert 't' not in state
                state.add('t')
            jump('t', 'e', x)
    assert not state & {'t', 'e'}
    assert len(state) == 3*(m+n)//2 + 1 + twice
    assert all(u not in state or v not in state for u, v in edges)
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not use -O')
    arm_checks()
    for coefficients in [(1, 1), (2, 2), (2, 1)]:
        table(*coefficients)
    totals = [replay(i, j, twice) for i, j, twice in
              product(range(2, 13, 2), range(2, 13, 2), [False, True])]
    print('plays', len(totals), 'jumps', sum(totals))
