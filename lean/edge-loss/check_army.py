"""Check ordered batch requests on three six-site boards."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product

N = 6
V = range(N)
MASKS = range(1 << N)
LIVE = [tuple((s >> i) & 1 for i in V) for s in MASKS]


@cache
def words(bound):
    out = [((), (0,)*N)]
    for batch in range(1, 1 << N):
        if batch.bit_count() <= bound:
            for rest, mult in words(bound-batch.bit_count()):
                demand = tuple(mult[i]+LIVE[batch][i] for i in V)
                out.append(((batch,)+rest, demand))
    return out


def integer_minima(rules):
    """All multisets of jumps with no ordering or occupancy constraints."""
    costs = {}
    for size in range(N):  # A nonempty demand requires < N jumps.
        for chosen in combinations_with_replacement(rules, size):
            delta = [0]*N
            for i, j, k in chosen:
                delta[i] += 1
                delta[j] += 1
                delta[k] -= 1
            for s in MASKS:
                if s.bit_count() < size:
                    continue
                remaining = [LIVE[s][i]-delta[i] for i in V]
                if min(remaining) < 0:
                    continue
                for demand in product(*(range(x+1) for x in remaining)):
                    costs.setdefault((s, demand), size)
    return costs


def check(rules):
    moves = [(1 << i | 1 << j, 1 << k) for i, j, k in rules]

    @cache
    def legal(s, word):
        if not word:
            return 0
        best = N+1
        if s & word[0] == word[0]:
            best = legal(s ^ word[0], word[1:])
        for pair, dest in moves:
            if s & pair == pair and not s & dest:
                best = min(best, 1+legal(s ^ pair ^ dest, word))
        return best

    costs = integer_minima(rules)
    counts = Counter()
    for s in MASKS:
        for word, demand in words(s.bit_count()):
            exact = legal(s, word)
            assert costs.get((s, demand), N+1) == exact, (rules, s, word)
            counts[exact if exact <= N else 'no'] += 1
    legal.cache_clear()
    return counts


def graph_rules(edges):
    adj = [set() for _ in V]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return sorted({(min(i, j), max(i, j), k) for j in V
                   for i in adj[j] for k in adj[j] if i != k})


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without Python -O")
    path = graph_rules((i, i+1) for i in range(5))
    complete = graph_rules(product(range(3), range(3, 6)))
    directed = [(0, 1, 2), (2, 3, 4), (4, 1, 5), (4, 5, 0), (1, 5, 2), (2, 3, 1)]
    for name, rules in [('P6', path), ('K33', complete), ('directed', directed)]:
        counts = check(rules)
        assert counts.total() == 516111
        if name == 'directed':
            assert counts[3] == 10
        print(name, counts.total(), dict(counts))
