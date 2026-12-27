"""Five-heap paths from inversions of Auxiliary Nim. Python 3.12."""
from critical import B, C, M, T, solve


def small():
    # Literal mex from all children for (h,1,v), h,v<M.
    g = []
    inverse = [{} for _ in range(M)]
    for h in range(M):
        row = []
        for v in range(M):
            seen = {h ^ v}
            for i in range(h):
                seen.update((g[i][v], i ^ v))
            for j in range(v):
                seen.update((row[j], h ^ j))
            b = 0
            while b in seen:
                b += 1
            row.append(b)
            assert b not in inverse[v]
            inverse[v][b] = h
        g.append(row)
    return g, inverse


def expected(b, r):
    if not b or b % 2:
        return None
    if b & (b-1) == 0:
        if (r+1) % (2*b) == 0:
            return (2, 3, 4, 5, 7, 8, 9)[b.bit_length()-2]
        return None
    if b == 192:
        if 95 <= r <= 127 and r % 4 == 3:
            return 163-(r-95)//2
        if r == 147:
            return 128
        if (148 <= r <= 164 or 212 <= r <= 230) and r % 2 == 0:
            return 109
        if (159 <= r <= 191 or 227 <= r) and r % 4 == 3:
            return 131
        if 211 <= r <= 225 and r % 2:
            return 113
        return None
    if b in (12, 48):
        return b-1 if r % 4 == 3 and r & b else None
    return b if r % 2 and r & b else None


def solve_paths():
    shifts = solve()
    g, inverse = small()
    forbidden = [set() for _ in range(M)]
    first = C+2*M
    total = 0
    for b in range(1, B+1):
        # In the coordinates below zero means first+(b-1)*T.
        line = shifts[b]
        values = [i+line[(i+first-C) % T] for i in range(T+2*b)]
        allowed = []
        for h in range(T):
            row = []
            for v in values[h+1:h+2*b]:
                if v >= values[h] or abs(v-h) > b or v-h in forbidden[h % M]:
                    continue
                if h//M == v//M and g[h % M][v % M] <= b:
                    continue
                if v//M*M + inverse[v % M].get(b, 10*M) < h:
                    continue
                row.append(v-h)
            allowed.append(sorted(row))
        total += sum(map(len, allowed))
        lo, hi = set(), set(range(-b, b))
        for h, row in enumerate(allowed):
            for occupied in (lo, hi):
                for j in row:
                    if h+j not in occupied:
                        occupied.add(h+j)
                        break
                occupied.discard(h-b)
            assert lo <= hi
            if h == 2*b-1:
                assert lo == hi
        saved = {v-T for v in lo}
        for h, row in enumerate(allowed, T):
            gap = next((j for j in row if h+j not in lo), None)
            assert gap == expected(b, h % M), (b, h, gap)
            if gap is not None:
                lo.add(h+gap)
            lo.discard(h-b)
        assert saved == {v-2*T for v in lo}
        for r in range(M):
            gap = expected(b, r)
            if gap is not None:
                forbidden[r].add(gap)
        if b == 192:
            print('b=192 candidates', sum(map(len, allowed)), 'maximum', max(map(len, allowed)))
    print('all', B, 'bounds merged after 2b or sooner, candidates', total)
    print('tail from', first+B*T, 'comparisons', B*T)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    solve_paths()
