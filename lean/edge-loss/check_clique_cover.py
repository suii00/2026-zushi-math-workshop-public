"""Finite certificate for prescribed terminals in a partition into cliques."""
from functools import lru_cache
from itertools import combinations_with_replacement, product

WORDS = ('',) + tuple('D U DC DD DL DU UC UL UCD UCL UCU'.split())
FEE = tuple(3 * (w.count('C') - w.count('U') + w.count('L')) for w in WORDS)
NONE = -10**6
B = tuple(0 if w == 'D' else NONE for w in WORDS)
I = tuple(1 if w in ('', 'DC') else -2 if w == 'D' else NONE for w in WORDS)
PAIRS = {'CU': '', 'DL': '', 'LD': '', 'UC': '', 'DD': 'U', 'DC': 'L'}


def variants(w, limit):
    # Add neutral operations at the start and on either side of each letter.
    loops = ['DC']
    for c in w:
        loops.extend(('CD' if c == 'C' else 'DC', c, 'DC' if c == 'C' else 'CD'))
    r = {''}
    for part in loops:
        if len(part) == 2:
            r = {s + i * part for s in r for i in range(1 + (limit - len(s)) // 2)}
        else:
            r = {s + part for s in r if len(s) < limit}
    return r


def synchronize(a, b, out=''):
    if len(a) < len(b) or len(out) + len(a) - len(b) > 3:
        return
    if not b:
        if out + a in WORDS:
            yield WORDS.index(out + a)
        return
    yield from synchronize(a[1:], b, out + a[0])
    if a[0] + b[0] in PAIRS:
        yield from synchronize(a[1:], b[1:], out + PAIRS[a[0] + b[0]])


RULES = sorted({(i, j, k)
                for i, w in enumerate(WORDS) for j, v in enumerate(WORDS)
                for a in variants(w, 6) for b in variants(v, 4)
                for k in synchronize(a, b)})


@lru_cache(None)
def join(x, y):
    z = [NONE] * len(WORDS)
    for i, j, k in RULES:
        if x[i] != NONE and y[j] != NONE:
            z[k] = max(z[k], x[i] + y[j])
    return tuple(z)


@lru_cache(None)
def clique(parts):
    # Take maxima over rooted assembly orders. Each word chooses its own order.
    if len(parts) == 1:
        return parts[0]
    z = [NONE] * len(WORDS)
    for mask in range(1, 1 << (len(parts) - 1)):
        left = [parts[0]]
        right = []
        for i, t in enumerate(parts[1:]):
            (right if mask >> i & 1 else left).append(t)
        for i in range(len(right)):
            r = right[i:] + right[:i]
            v = join(clique(tuple(left)), clique(tuple(r)))
            z = list(map(max, z, v))
    return tuple(z)


def covers(rows, x):
    return any(all(a <= b for a, b in zip(row, x)) for row in rows)


def minimal(rows):
    result = []
    for x in sorted(set(rows)):
        if not covers(result, x):
            result.append(x)
    return result


def kind(x):
    def has(*words):
        return all(x[WORDS.index(w)] >= 0 for w in words)
    if has('DD') or has('UCU'):
        return 0
    if has('D'):
        return 1
    assert has('U', 'UCD')
    return 2


def cores(A):
    leftover = [()] + [(x,) for x in A]
    leftover += list(combinations_with_replacement([x for x in A if kind(x)], 2))
    return ((x, I) + t for x, t in product(A, leftover))


def candidate():
    A, T = [B], []
    while True:
        a = minimal(A + [join(x, y) for x, y in product(A, T)])
        t = minimal(T + [clique(c) for c in cores(a)])
        if (a, t) == (A, T):
            return A, T
        A, T = a, t


def check():
    A, T = candidate()
    assert covers(A, B)
    for x, y in product(A, T):
        assert covers(A, join(x, y))
    for x in A:
        kind(x)
    score = lambda x: max(v - fee for v, fee in zip(x, FEE))
    assert min(map(score, T)) >= 1
    rows = list(cores(A))
    for c in rows:
        assert covers(T, clique(c))
        assert score(clique((I, c[0]) + c[2:])) >= 1
    print('rules', len(RULES), 'attachments', len(A), 'groups', len(T))
    print('types', [list(map(kind, A)).count(i) for i in range(3)])
    print('joins', len(A) * len(T), 'cores', len(rows), 'two root choices')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
