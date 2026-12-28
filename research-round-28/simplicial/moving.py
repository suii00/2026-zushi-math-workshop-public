"""Moving holes for Auxiliary Nim. Python 3.12, standard library only."""
from math import gcd

WIDTH, CUT, LIMIT = 256, 65536, 192


def direct():
    # Move masks use both legal XOR reductions and earlier SG values.
    rows = [0] * (LIMIT+1)
    out = [[] for _ in rows]
    for c in range(0, CUT+3*WIDTH, WIDTH):
        if c == CUT:
            saved = rows[:]
        for r in range(WIDTH):
            column = 0
            for i, mask in enumerate(rows):
                nim = 1 << (r ^ i)
                bad = mask | nim | column
                take = (bad+1) & ~bad
                rows[i] |= take | nim
                column |= take | nim
                if c >= CUT:
                    out[i].append(take.bit_length()-1-r)
        rows = [v >> WIDTH for v in rows]
    assert saved == rows
    return saved, out


def period(word):
    n = len(word)
    return next(p for p in range(1, n+1) if n % p == 0 and word[p:] == word[:-p])


def verify(b, record, out):
    width = 1 << b.bit_length()
    t = (1 if b <= 24 else 3)*width
    for i in range(b):
        # Lower rows start and finish one input period in the same state.
        seen = record[i]
        for r in range(t):
            seen |= 1 << (r+out[i][r])
        assert (seen >> t) == record[i]
    assert all(out[b-1][r] == b for r in range(t))
    banned = []
    right = 0
    for r in range(t):
        right |= 1 << (r ^ b)
        others = 0
        for i in range(b):
            others |= (1 << (r ^ i)) | (1 << (r+out[i][r]))
        banned.append(right | others)

    pin = 1 << (b-1)
    full = pin-2
    assert record[b] & (1 << b) and not record[b] & pin
    actual = full & ~record[b]

    def advance(x):
        assert x & ~full == 0
        y = x | pin
        moves = []
        for r in range(t):
            y |= 1 << (r+b+1)
            free = y & ~banned[r]
            take = free & -free
            assert take
            y ^= take
            moves.append(take.bit_length()-1-r)
        y >>= t+1
        y <<= 1
        assert y & pin and not y & ~(full | pin)
        return y ^ pin, moves

    def orbit(x):
        seen = {}
        values = []
        while x not in seen:
            seen[x] = len(seen)
            x, extra = advance(x)
            values.extend(extra)
        start = seen[x]
        lam = len(seen)-start
        p = period(values[t*start:])
        assert lam == p // gcd(p, t)
        return start, lam, p

    assert advance(0)[0] == 0
    upper = full
    steps = 0
    while True:
        nxt = advance(upper)[0]
        assert not nxt & ~upper
        if nxt == upper:
            break
        upper = nxt
        steps += 1

    assert not actual & ~upper
    _, moves = advance(actual)
    assert moves == out[b][:t]
    u, k = upper.bit_count(), actual.bit_count()
    assert steps <= b-2-u
    early, real_cycle, real = orbit(actual)
    assert early == 0 and real == period(out[b])
    assert (b+1)*real-sum(out[b][:real]) == (k+1)*real

    # One extra hole in the invariant interval.
    lengths = {}
    seen = set()
    for i in range(1, b-1):
        x = 1 << i
        if x in seen or not x & upper:
            continue
        path = []
        while x not in seen:
            seen.add(x)
            path.append(x)
            x = advance(x)[0]
            assert x.bit_count() == 1 and x & upper
        if x in path:
            length = len(path)-path.index(x)
            begin, q, p = orbit(x)
            assert begin == 0 and q == length
            lengths.setdefault((q, p), []).append(x.bit_length()-1)

    print("row", b, "T", t, "s", steps, "u", u, "k", k,
          "actual", real_cycle, real, "one", [(q, p, len(xs), min(xs))
                                                for (q, p), xs in sorted(lengths.items())])
    if b == 48:
        assert u == 7
        x = upper
        while x:
            assert advance(x)[0] == x
            x = (x-1) & upper


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    states, values = direct()
    for row in (2, 10, 12, 20, 24, 28, 48, 96, 112, 192):
        verify(row, states, values)
