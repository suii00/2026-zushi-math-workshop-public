"""Find pumpable cuts without requiring equal lengths in the source."""
from functools import lru_cache
from itertools import product
from math import gcd
import json
import sys


def expand(w):
    return ''.join(('0012', '112', '022')[int(c)] for c in w)


def vec(w):
    return tuple(w.count(c) for c in '012')


def delta(x, y, z):
    return tuple(a - 2*b + c for a, b, c in zip(x, y, z))


def matrix(v):
    a, b, c = v
    return 2*a+c, a+2*b, a+b+2*c


def profiles(limit):
    columns = [(a, b) for a in range(limit+1) for b in range(limit+1-a) if a+b]
    classes = {}
    for p in product(columns, repeat=3):
        z = tuple(p[i-2][0]*p[i-1][1] - p[i-1][0]*p[i-2][1] for i in range(3))
        g = gcd(*z)
        if g:
            z = tuple(i//g for i in z)
            key = max(z, tuple(-i for i in z))
            classes.setdefault(key, p)
    return classes


def search(columns, radius, generation, max_gap):
    k = (radius + 1)//2

    def encode(v):
        return tuple(sum(a*b for a, b in zip(row, v)) for row in zip(*columns))

    @lru_cache(None)
    def shifts(ctx):
        left = expand(ctx[:k])
        word = left + expand(ctx[k:])
        i = len(left)
        table = {}
        for offset in range(-radius, radius+1):
            j = i+offset
            corr = vec(word[i:j]) if i <= j else tuple(-a for a in vec(word[j:i]))
            table[encode(corr)] = (offset, word[j-k:j+k], corr)
        return table

    def moves(node):
        contexts, diffs = node
        matrices = [matrix(d) for d in diffs]
        v, w = map(encode, matrices)
        first, second, third, fourth = map(shifts, contexts)
        for a, b in product(first, second):
            c = (2*b[0]-a[0]-v[0], 2*b[1]-a[1]-v[1])
            if c not in third:
                continue
            d = (2*c[0]-b[0]-w[0], 2*c[1]-b[1]-w[1])
            if d not in fourth:
                continue
            offsets, children, corrections = zip(first[a], second[b], third[c], fourth[d])
            new = []
            for i, m in enumerate(matrices):
                change = delta(*corrections[i:i+3])
                new.append(tuple(t+u for t, u in zip(m, change)))
            yield (children, tuple(new)), offsets

    active = {}
    closed = set()
    path = []

    def walk(node):
        if node in active:
            mid = active[node]
            return path[:mid], path[mid:]
        if node in closed:
            return None
        active[node] = len(path)
        for child, offsets in moves(node):
            path.append(offsets)
            result = walk(child)
            if result:
                return result
            path.pop()
        del active[node]
        closed.add(node)
        return None

    word = '0'
    for _ in range(generation):
        word = expand(word)
    prefixes = [(0, 0)]
    for c in word:
        x, y = columns[int(c)]
        a, b = prefixes[-1]
        prefixes.append((a+x, b+y))
    pos = {prefixes[i]:i for i in range(k, len(word)-k+1)}
    for h in range(radius+1, max_gap+1):
        for i in range(k, len(word)-k-h+1):
            a, b = prefixes[i], prefixes[i+h]
            c = (2*b[0]-a[0], 2*b[1]-a[1])
            if c not in pos or pos[c]-i-h <= radius:
                continue
            d = (2*c[0]-b[0], 2*c[1]-b[1])
            if d not in pos or pos[d]-pos[c] <= radius:
                continue
            cuts = i, i+h, pos[c], pos[d]
            ctx = tuple(word[j-k:j+k] for j in cuts)
            blocks = [vec(word[u:v]) for u, v in zip(cuts, cuts[1:])]
            diffs = tuple(tuple(y-x for x, y in zip(u,v)) for u,v in zip(blocks, blocks[1:]))
            solution = walk((ctx, diffs))
            if solution:
                access, cycle = solution
                return dict(g=generation, cuts=cuts, radius=radius, access=access, cycle=cycle)


if __name__ == '__main__':
    level = int(sys.argv[1])
    for z, p in profiles(level).items():
        for params in [(3, 5, 40), (6, 6, 80), (12, 6, 150), (20, 7, 240),
                       (35, 7, 450), (45, 8, 850)]:
            cert = search(p, *params)
            if cert:
                print(json.dumps(dict(z=z, **cert)), flush=True)
                break
        else:
            print('unresolved', z, file=sys.stderr, flush=True)
