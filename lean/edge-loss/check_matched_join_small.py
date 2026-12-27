"""Independent local parsing and direct board enumeration."""
from functools import cache
from itertools import combinations, permutations, product
from sys import stdin


def local():
    """Read each word from the front, testing possible incident jumps."""
    words = ("", "S", "U", "SR", "UR", "SD", "UD", "URU", "SS", "URUR",
             "SRU", "SU", "US", "SUR", "URD", "URR", "URS")
    w = len(words)

    @cache
    def stops(pegged, pending):
        if not any(pending):
            return frozenset([pegged])
        # Entries are (edge, first letter). Edge 0 goes to the parent.
        children = range(1, len(pending))
        if pegged:
            choices = [((0, "S"),)]
            for i in children:
                choices += [((i, "D"),), ((i, "S"), (0, "U")),
                            ((i, "R"), (0, "D"))]
            for i, j in permutations(children, 2):
                choices.append(((i, "S"), (j, "R")))
        else:
            choices = [((0, "R"),)] + [((i, "U"),) for i in children]
        out = set()
        for jump in choices:
            if all(pending[e].startswith(symbol) for e, symbol in jump):
                tail = list(pending)
                for e, _ in jump:
                    tail[e] = tail[e][1:]
                out.update(stops(1-pegged, tuple(tail)))
        return frozenset(out)

    expected = set()
    for k in (1, 2):
        for codes in product(range(w), repeat=k+1):
            if not codes[0]:
                continue
            for peg in stops(1, tuple(words[i] for i in codes)):
                for side in (0, 1):
                    value = peg * (-2 if side else 1)
                    expected.add((k, side, codes[0], value, *codes[1:]))
                    if peg == side:
                        for i in range(k+1):
                            chosen = list(codes)
                            chosen[i] += w
                            v = value + (2 if i else 0)
                            expected.add((k, side, chosen[0], v, *chosen[1:]))
    got = {tuple(map(int, line.split())) for line in stdin}
    assert expected == got
    print("local records", len(got))


def one(board, leaves):
    r, s, x, y, u, v, c, d = 0, 1, 4, 5, 8, 9, 12, 13
    n = 14 if not leaves else 16
    adj = [0]*n

    def link(a, b):
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    for start in (r, x, u):
        for a, b in combinations(range(start, start+4), 2):
            link(a, b)
    link(r, c)
    link(c, d)
    if board == 'star':
        link(c, x)
        link(d, u)
    else:
        link(d, x)
        link(x if board == 'fork' else y, u)
    if leaves == 'split':
        link(c, 14)
        link(d, 15)
    elif leaves:
        w = c if leaves == 'c' else d
        link(w, 14)
        link(w, 15)

    def bits(mask):
        while mask:
            lo = mask & -mask
            yield lo
            mask ^= lo

    def neighbours(bit):
        return adj[bit.bit_length()-1]

    @cache
    def numbers(m):
        if not m:
            return 0, 0
        i = m & -m
        rest = m-i
        a, b = numbers(rest)
        a = max(a, 1+numbers(rest & ~neighbours(i))[0])
        for j in bits(rest & neighbours(i)):
            b = max(b, 1+numbers(rest-j)[1])
        return a, b

    def connected(m):
        seen = m & -m
        fringe = seen
        while fringe:
            i = fringe & -fringe
            extras = neighbours(i) & m & ~seen
            seen |= extras
            fringe = (fringe-i) | extras
        return seen == m

    full = (1 << n)-1
    a, b = numbers(full)
    assert n-a-b == 3
    given = sum(1 << z for z in (r, s, x, y, u, v))
    h = full-given
    cd = (1 << c)+(1 << d)
    assert numbers(h) == (a, n-6-a)
    assert (1+numbers(h-cd)[1] == n-6-a) == (leaves != 'split')
    if leaves and leaves != 'split':
        i = 1 << w
        assert 1+numbers((h-i) & ~neighbours(i))[0] < a

    valid = short = 0
    shapes = set()
    for six in combinations(range(n), 6):
        e = sum(1 << i for i in six)
        if numbers(e)[1] != 3 or numbers(full-e) != (a, n-6-a):
            continue
        valid += 1
        if connected(e) or any(connected(e | j) for j in bits(full-e)):
            short += 1
        rest = full-e
        for p in bits(rest):
            for q in bits(neighbours(p) & rest):
                if (1+numbers(rest-(p|q))[1] != n-6-a or
                        not connected(e | p | q)):
                    continue
                for t, w, i, j, l, m in permutations(1 << k for k in six):
                    if not (t & neighbours(w) and w & neighbours(p) and
                            i & neighbours(j) and l & neighbours(m)):
                        continue
                    if i & neighbours(p) and l & neighbours(q):
                        shapes.add('star')
                    if i & neighbours(q):
                        if l & neighbours(j):
                            shapes.add('path')
                        if l & neighbours(i):
                            shapes.add('fork')
    assert not short
    assert shapes == (set() if leaves == 'split' else {board})

    moves = [(i | j, k) for j in bits(full)
             for i in bits(neighbours(j)) for k in bits(neighbours(j)-i)]

    @cache
    def end(m):
        return max((end((m-p)|q) for p, q in moves if (m & (p|q)) == p),
                   default=m.bit_count())

    f = max(end(full-i) for i in bits(full))
    assert 2*f >= a
    return n, a, b, f, valid, sorted(shapes)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    local()
    for family in ('path', 'fork', 'star'):
        for root in ('', 'c', 'd', 'split'):
            print(family, root or 'none', one(family, root))
