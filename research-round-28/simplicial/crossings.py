"""Bit inclusion and the candidate heights when an interval crosses a power of two."""

from pathlib import Path
import runpy


def examine(p, g, solve):
    upper = 2*p
    solve['complete'].__globals__['CAP'] = upper-1
    state = [solve['EMPTY']]*(upper+6)
    observed = set()
    pairs = actual = candidates = tight = 0
    for h in range(7*p):
        left = [state[1][i] for i in solve['SWAP']]
        for d in range(upper+4):
            up = state[d+1]
            q = solve['complete'](up, left)
            left = [a | w for a, w in zip(left, q)]
            state[d] = [a | w for a, w in zip(up, q)]
            y = h+d
            for mask, endpoint, middle in ((5, h, y), (6, y, h)):
                if q[mask] and middle:
                    b = q[mask].bit_length()-1
                    assert b & endpoint not in (b, endpoint)
            c = h // upper * upper
            r, s = c+p-h, y-c-p
            if not (h and 1 <= r <= p and 0 <= s < p):
                continue
            pairs += 1
            size = s+1 - (1 << s.bit_count())
            used = {g[t][p+s]-p for t in range(p-r+1)}
            pool = {a for a in range(min(p, p+s-r+1))
                    if a & s != a and a not in used}
            assert len(pool) <= size
            candidates += len(pool)
            if size and len(pool) == size:
                tight += 1
            if q[6]:
                b = q[6].bit_length()-1
                if b >= p:
                    assert b-p in pool
                    actual += 1
                    if len(pool) == size == 1:
                        observed.add((p, c, r, s, b))
            if r == 1 and q[5]:
                assert q[5].bit_length()-1 < p
    print('p pairs remaining positive-tight actual', p, pairs, candidates, tight, actual)
    if p >= 8:
        assert (p, 0, p-3, 2, p+5) in observed


def check_bands(g, solve):
    cap = 255
    solve['complete'].__globals__['CAP'] = cap
    state = [solve['EMPTY']]*(cap+6)
    inverse = [{z: i for i, z in enumerate(g[b])} for b in range(cap+1)]
    paths = exceptional = holes = direct = 0
    first_exception = None
    weak = 0
    for h in range(769):
        left = [state[1][i] for i in solve['SWAP']]
        for d in range(cap+4):
            up = state[d+1]
            record = solve['complete'](up, left)
            left = [a | w for a, w in zip(left, record)]
            state[d] = [a | w for a, w in zip(up, record)]
            if not h or not d:
                continue
            y = h+d
            p = 1 << ((h ^ y).bit_length()-1)
            q = 2*p
            while y & q:
                q *= 2
            c = h - h % (2*p)
            s = y-c-p
            r = c+p-h
            for mask, endpoint, middle in ((5, h, y), (6, y, h)):
                if not record[mask]:
                    continue
                paths += 1
                b = record[mask].bit_length()-1
                assert b < g[h][y] < 2*q
                assert b & endpoint not in (b, endpoint)
                k = 1 << (b.bit_length()-1)
                if b >= p and (r > s+1 or c % (4*p) == 0):
                    assert mask != 6 or s & (s+1)
                    assert mask != 5 or r != 1
                    direct += 1
                assert endpoint ^ b < len(g)
                if endpoint not in inverse[b]:
                    holes += 1
                else:
                    i = inverse[b][endpoint]
                    assert middle < i < endpoint ^ b
                    assert i < g[b][endpoint-1]
                bad = k > p and k != q
                bad |= mask == 5 and k < p
                bad |= mask == 6 and k == p and b < 2*p-d+2
                if bad:
                    assert endpoint ^ b <= middle+1
                    weak += 1
                if endpoint ^ b <= middle+1:
                    assert endpoint not in inverse[b]
                    exceptional += 1
                    if first_exception is None:
                        first_exception = (mask, b, h, y)
    print('paths, holes, exceptions, high tests', paths, holes, exceptional, direct)
    print('first exception, violations of bands', first_exception, weak)


def main():
    root = Path(__file__).resolve().parents[2]
    solve = runpy.run_path(str(root/'research-round-26/simplicial/tail.py'))
    g = runpy.run_path(str(Path(__file__).with_name('residues.py')))['grundy'](1536)
    for p in (2, 4, 8, 16, 32, 64, 128):
        examine(p, g, solve)
    check_bands(g, solve)


if __name__ == '__main__':
    main()
