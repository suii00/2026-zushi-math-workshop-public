"""Test a new central pair with a path of three connecting vertices."""
from functools import cache
from itertools import combinations


def run(target, fork):
    n = 18
    r, s, u, v, x, y, c, k, d, z, a, b = 0, 1, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15
    h, leaf = 16, 17
    adj = [0]*n

    def add(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    j = d if target else z
    for block in (range(4), range(4, 8), (d if not target else z, a, b)):
        for p, q in combinations(block, 2):
            add(p, q)
    for p, q in ((r, h), (h, leaf), (h, c), (c, k), (c, d), (d, z), (d, x), (x, y), (j, y),
                 (j, x), (x if fork else y, u)):
        add(p, q)

    def mask(*vertices):
        return sum(1 << i for i in vertices)

    def bits(m):
        while m:
            lo = m & -m
            yield lo
            m -= lo

    def near(lo):
        return adj[lo.bit_length()-1]

    @cache
    def numbers(m):
        if not m:
            return 0, 0
        i = m & -m
        left = m-i
        alpha, nu = numbers(left)
        alpha = max(alpha, 1+numbers(left & ~near(i))[0])
        for h in bits(near(i) & left):
            nu = max(nu, 1+numbers(left-h)[1])
        return alpha, nu

    def connected(m):
        seen = fringe = m & -m
        while fringe:
            i = fringe & -fringe
            new = near(i) & m & ~seen
            fringe = (fringe-i) | new
            seen |= new
        return seen == m

    board = (1 << n)-1
    alpha, nu = numbers(board)
    assert (alpha, nu) == (6, 9)
    old = mask(r, s, x, y, u, v)
    required = (alpha, n-6-alpha)
    assert numbers(board-old) == required
    assert numbers(board-old-(1 << j))[0] < alpha
    assert adj[y] & (board-old) == 1 << j
    assert 1+numbers(board-old-mask(c, d))[1] < required[1]

    # Replace xy by dz. The vertex between dz and uv has mate in xy.
    second = x if fork else y
    new = mask(r, s, d, z, u, v)
    assert numbers(board-new) == required and numbers(new)[1] == 3
    assert connected(new | mask(h, c, second))
    rest = board-new-mask(h, leaf, c, k, x, y)
    assert 3+numbers(rest)[1] == required[1]

    valid = short = internal = 0
    for subset in combinations(range(n), 6):
        chosen = mask(*subset)
        rem = board-chosen
        if numbers(chosen)[1] != 3 or numbers(rem) != required:
            continue
        valid += 1
        if any(connected(chosen | i | t) for i, t in combinations(bits(rem), 2)):
            short += 1
        if any(connected(chosen | i | t | w) and 1+numbers(rem-i-t)[1] == required[1]
               for i in bits(rem) for t in bits(rem & near(i)) if i < t
               for w in bits(rem-i-t)):
            internal += 1

    moves = [(i | h, l) for h in bits(board) for i in bits(near(h))
             for l in bits(near(h)-i)]

    @cache
    def end(m):
        return max((end(m-p+q) for p, q in moves if m & (p|q) == p),
                   default=m.bit_count())

    score = max(end(board-i) for i in bits(board))
    assert 2*score >= alpha
    assert bool(short) == bool(internal) == (fork and not target)
    return valid, short, internal, score


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    for inside in (True, False):
        for branch in (False, True):
            print('target' if inside else 'cover',
                  'fork' if branch else 'path', run(inside, branch))
