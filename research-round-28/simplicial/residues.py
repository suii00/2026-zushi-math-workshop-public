"""Independent mex table and direct tests of the three-heap replies."""


def grundy(limit):
    # Bits record the values seen when reducing one coordinate, with
    # or without removing the middle 1. No symmetry assumption.
    g = []
    columns = [0]*limit
    for x in range(limit):
        line = []
        row = 0
        for y in range(limit):
            take = 1 << (x ^ y)
            bad = row | columns[y] | take
            bit = (bad+1) & ~bad
            line.append(bit.bit_length()-1)
            row |= bit | take
            columns[y] |= bit | take
        g.append(line)
    return g


def binary_gaps(limit):
    g = grundy(limit)
    count = 0
    for x in range(limit):
        for y in range(limit):
            z = x & y
            if z & (z+1) == 0:
                assert g[x][y] == x+y+1
                count += 1
    print("AND pairs", count)
    return g


def check(g, d, p, c):
    q = p+d
    h, v = c+p-1, c+q-1
    assert g[h][v] == p+q-1
    for b in range(d, g[h][v]):
        i = c+b-p
        assert 0 <= i <= v and g[i][h] == b
        if b >= q:
            i = c+b-q
            assert 0 <= i <= h and g[i][v] == b
        else:
            i = c+q-2-b
            assert 0 <= i <= h and g[b][i] == v
    return g[h][v] - d


def main():
    g = binary_gaps(1280)
    n = candidates = 0
    for d in range(1, 129):
        for k in range(d.bit_length()):
            p = 1 << k
            if d % p > 1:
                continue
            modulus = 1 << (d+2*p-1).bit_length()
            for c in (modulus, 2*modulus):
                n += 1
                candidates += check(g, d, p, c)
    print("triples", n, "height candidates", candidates)
    for k in range(2, 24):
        d = 1 << k
        old = {0} | {1 << j for j in range(k)}
        old |= {h + 2*d for h in old}
        new = {(1 << j) - 1 + shift for j in range(2, k)
               for shift in (0, 2*d)} | {d-1}
        assert old.isdisjoint(new) and len(old | new) == 4*k-1
    print("density count", 4*k-1, "classes at k", k)


if __name__ == "__main__":
    main()
