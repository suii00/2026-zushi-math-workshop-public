"""Dyadic exceptional sets and the minimum observation lengths of Census.md."""


def holes(d, s):
    # Residues refer to h+d.
    return set(range(d)) | {
        (1 << s)-(1 << j)+a
        for j in range(d.bit_length()-1, s)
        for a in range(d//2, min(d, 1 << j))}


def verify_holes():
    cases = 0
    for d in range(1, 257):
        e = d.bit_length()-1
        for s in range(e+3, e+10):
            m = 1 << s
            a = holes(d, s)
            assert len(a) == (1 << e)+(s-e)*((d+1)//2)
            assert {z % m for z in holes(d, s+1)} <= a
            assert not any(m//4 <= z < m//2 for z in a)
            cases += 1
    print("dyadic checks", cases)


def missing(h):
    # The residue table in round 28, after the transient.
    k, r = divmod(h, 256)
    if r % 4 != 3 or not (159 <= r <= 191 or r >= 227):
        return False
    if r in (191, 255):
        return False
    if r == 239:
        return k not in {1, 2, 5, 8, 11, 12, 13, 19, 20, 28, 29, 32, 33,
                         36, 42, 44, 52, 54, 55, 59, 60, 65, 72, 76, 77,
                         84, 86, 87, 92, 97, 100, 101, 108, 109, 112,
                         116, 120, 123}
    if r == 247:
        return k != 91
    if r == 251:
        return k not in {6, 15, 16, 31, 35, 38, 40, 53, 110, 117, 118}
    return True


def lengths(word):
    # Lexicographic ranks of all circular blocks of lengths 1, 2, 4, ...
    n = len(word)
    assert n > 1 and not n & (n-1)
    levels = [word]
    w = 1
    while w < n:
        a = levels[-1]
        pairs = [(a[i], a[(i+w) % n]) for i in range(n)]
        ids = {p: i for i, p in enumerate(sorted(set(pairs)))}
        levels.append([ids[p] for p in pairs])
        w *= 2
    ranks = levels[-1]
    assert len(set(ranks)) == n
    order = sorted(range(n), key=ranks.__getitem__)
    ans = [(0, 0, 0)]*len(levels)
    for x, y in zip(order, order[1:]):
        common = 0
        for j in reversed(range(len(levels)-1)):
            a = levels[j]
            if a[(x+common) % n] == a[(y+common) % n]:
                common += 1 << j
        k = (abs(x-y) & -abs(x-y)).bit_length()
        ans[k] = max(ans[k], (common+1, x, y))
    for i in range(1, len(ans)):
        ans[i] = max(ans[i], ans[i-1])
    return ans[1:]


def naive(word):
    n = len(word)
    w = word+word
    return [next(length for length in range(1, n+1)
                 if all(w[i:i+length] != w[j:j+length]
                        for i in range(n) for j in range(i)
                        if (i-j) % (1 << k)))
            for k in range(1, n.bit_length())]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    verify_holes()
    for n in (2, 4, 8):
        for v in range(1 << n):
            w = [v >> i & 1 for i in range(n)]
            if w[:n//2] != w[n//2:]:
                assert [r[0] for r in lengths(w)] == naive(w)
    a = [missing(i) for i in range(1 << 15)]
    assert sum(a) == 1870
    for k, (length, x, y) in enumerate(lengths(a), 1):
        assert (x-y) % (1 << k)
        assert (a+a)[x:x+length-1] == (a+a)[y:y+length-1]
        assert (a+a)[x+length-1] != (a+a)[y+length-1]
        print(k, length, x, y)
