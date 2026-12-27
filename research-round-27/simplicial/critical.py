"""Auxiliary Nim: SG and mex with one move deleted. Python 3.12, no packages."""

M, B, C, T = 256, 254, 65536, 768


def low(b, h):
    """True if g_b(h) falls short of h+b+1 in the claimed tail."""
    if b % 2 or not (h & b):
        return False
    if b & (b-1) == 0:
        return h % (2*b) != 2*b-1
    if b in (12, 48):
        return h % 4 != 3
    if b == 192:
        return h % 4 != 3 or h % 64 < 31
    return h % 2 == 0


def critical(b, h):
    """Only for positive even b. The move to (b-1,1,h) is omitted."""
    if b & (b-1) == 0:
        return h % (2*b) == 2*b-1
    if b in (12, 48, 192):
        return bool(h & b) and h % 4 == 3 and (b != 192 or h % 64 >= 31)
    return bool(h & b) and h % 2 == 1


def solve():
    rows = [0] * (B+1)
    out = [[] for _ in rows]
    changed = []
    for base in range(0, C+T, M):
        if base == C:
            saved = rows.copy()
        for r in range(M):
            col = 0
            for b in range(B+1):
                # rows[b], col store both g and xor values. Bit i means base+i.
                nim = 1 << (r ^ b)
                bad = rows[b] | nim | col
                g = (bad+1) & ~bad
                if base >= C:
                    h = base + r
                    shift = g.bit_length() - 1 - r
                    out[b].append(shift)
                    assert shift <= b+1
                    assert (shift < b+1) == low(b, h)
                    if b % 2:
                        # Moves to smaller i except i=b's SG; retain its xor.
                        leave = col | nim
                    elif b:
                        old = rows[b] | nim | leave
                        reduced = (old+1) & ~old
                        assert (reduced != g) == critical(b, h)
                        if reduced != g:
                            assert shift == b+1 and reduced == (1 << (r+b))
                            if b == 192:
                                changed.append(h-C)
                col |= nim | g
                rows[b] |= nim | g
        rows = [x >> M for x in rows]
    assert saved == rows
    print(f'states at {C}, {C+T} equal, rows 0..{B}')
    print(f'saturation checks {(B+1)*T}, omission checks {B//2*T}')
    periods = [next(p for p in range(1, T+1) if T % p == 0
                    and row[p:] == row[:-p]) for row in out]
    assert [(b, p) for b, p in enumerate(periods) if p & (p-1)] == [(24, 96)]
    print('only non-power-of-two minimal period for g_b(h)-h is 96 at b=24')
    for offset in range(0, T, M):
        assert out[192][offset+67] == 65 and out[192][offset+95] == 193
    assert len(changed) == 3*27 and changed[0] == 95 and 67 not in changed
    print('b=192 changes at', [r for r in changed if r < 256])
    return out


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    solve()
