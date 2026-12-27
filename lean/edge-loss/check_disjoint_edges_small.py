"""An independent two-vertex projection and exact plays for DisjointEdges.md."""
from functools import cache
from itertools import combinations
from sys import stdin

from check_simplicial_pairs_small import WORDS, bits, clique, numbers

NONE = -100000


def leaf(word, reserve):
    if not word:
        return NONE
    states = {3}
    for op in word:
        new = set()
        for k in states:
            for p, q in ((1, 2), (2, 1)):
                if op == "S" and k & p:
                    new.add(k-p)
                if op == "R" and not k & p:
                    new.add(k+p)
                if op == "U" and k & p and k & q:
                    new.add(k-p-q)
                if op == "D" and k & p and not k & q:
                    new.add(k-p+q)
        states = new
    return max((2*bool(k & a)-4*bool(k & b)-1
                for k in states for a, b in ((1, 2), (2, 1))
                if not (reserve and k & a)), default=NONE)


one = [leaf(w, r) for r in (False, True) for w in WORDS]
want = [v+w if v != NONE and w != NONE else NONE for v in one for w in one]
assert list(map(int, stdin)) == want
print("projection", len(want))


def partitions(k, m, size=0):
    if k == 0:
        if size == m:
            yield ()
        return
    for i in range(min(m, size+1)):
        for t in partitions(k-1, m, max(size, i+1)):
            yield (i,) + t


def check(m, owners, extra):
    vertices = [1 << i for i in range(2*m + len(owners))]
    adj = dict.fromkeys(vertices, 0)
    groups = [vertices[2*i:2*i+2] for i in range(m)]
    assigned = vertices[2*m:]
    for j, i in enumerate(owners):
        groups[i].append(assigned[j])
    for g in groups:
        clique(adj, g)
    for x, y in zip(assigned[::2], assigned[1::2]):
        clique(adj, (x, y))
    for i, j in extra:
        clique(adj, (vertices[i], vertices[j]))
    full = sum(adj)
    comp = 1
    while True:
        prev = comp
        for x in bits(prev):
            comp |= adj[x]
        if prev == comp:
            break
    if comp != full:
        return None
    assert numbers(adj, full) == (m, len(adj)//2)
    moves = {(p+q, r) for q in adj for p in bits(adj[q]) for r in bits(adj[q]-p)}

    @cache
    def play(k):
        return max((play(k-p+q) for p, q in moves if k & (p | q) == p),
                   default=k.bit_count())

    scores = [play(full-v) for v in vertices]
    play.cache_clear()
    assert 2*min(scores) >= m
    return scores


def test(m, pairs, augment):
    values = []
    for owners in partitions(2*pairs, m):
        choices = [()]
        if augment:
            for i, j in combinations(range(2*m+2*pairs), 2):
                if j < 2*m:
                    continue
                if i < 2*m:
                    if i//2 == owners[j-2*m]:
                        continue
                elif i//2 == j//2 or owners[i-2*m] == owners[j-2*m]:
                    continue
                choices.append(((i, j),))
        for extra in choices:
            scores = check(m, owners, extra)
            if scores is not None:
                values.extend(scores)
    print(m, pairs, len(values)//(2*m+2*pairs), len(values),
          min(values), max(values))


test(3, 2, True)
test(3, 3, False)
test(4, 3, False)
