"""Cross-check both algorithms by enumerating legal plays, including all withdrawals."""

from collections import Counter
from functools import cache
from itertools import permutations, product
from random import Random

from check_branch_gain import trees, encode
from service import minimum, rooted_capacity


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return [(1 << i | 1 << j, 1 << k, j) for j in range(n)
            for i, k in permutations(adj[j], 2)]


def root_test(limit):
    for n in range(1, limit+1):
        counts = Counter()
        for t in trees(n):
            edges, _ = encode(t)
            moves = graph(n, edges)
            children = [[] for _ in range(n)]
            for i, j in edges:
                children[i].append(j)

            @cache
            def count(s):
                ans = 1+count(s-1) if s & 1 else 0
                for take, put, _ in moves:
                    if take & s == take and not put & s:
                        ans = max(ans, count(s ^ take ^ put))
                return ans

            for s in range(1 << n):
                initial = [(s >> i) & 1 for i in range(n)]
                k = rooted_capacity(children, initial)
                assert k == count(s)
                counts[k] += 1
            count.cache_clear()
        print('root', n, len(trees(n)), counts.total(), max(counts), flush=True)


def general_test(limit):
    rng = Random(1337)
    for n in range(1, limit+1):
        pairs = [(i, j) for i in range(n) for j in range(i)]
        graphs = (range(1 << len(pairs)) if n <= 4 else
                  [rng.randrange(1 << len(pairs)) for _ in range(75)])
        counts = Counter()
        for mask in graphs:
            edges = [e for k, e in enumerate(pairs) if mask >> k & 1]
            moves = graph(n, edges)
            order = rng.sample(range(n), n)
            costs = [rng.randrange(5) for _ in range(n)]
            # infinity is strictly above all achievable costs
            inf = 4*n+1

            @cache
            def legal(s, d):
                if not any(d):
                    return 0
                ans = inf
                for i, x in enumerate(d):
                    if x and (1 << i) & s:
                        sub = d[:i]+(x-1,)+d[i+1:]
                        ans = min(ans, legal(s ^ (1 << i), sub))
                for take, put, j in moves:
                    if take & s == take and not put & s:
                        ans = min(ans, costs[j]+legal(s ^ take ^ put, d))
                return ans

            if n <= 4:
                demands = [d for d in product(range(n+1), repeat=n) if 1 <= sum(d) <= n]
                cases = [(s, d) for s in range(1 << n) for d in demands
                         if sum(d) <= s.bit_count() <= sum(d)+2]
            else:
                cases = []
                for _ in range(30):
                    s = rng.randrange(1, 1 << n)
                    total = max(1, s.bit_count()-rng.randrange(3))
                    req = Counter(rng.randrange(n) for _ in range(total))
                    cases.append((s, tuple(req[i] for i in range(n))))
            for s, d in cases:
                e = [(s >> i) & 1 for i in range(n)]
                actual = legal(s, d)
                answer = minimum(order, edges, e, d, costs)
                assert answer == (None if actual == inf else actual), (s, d, edges, costs)
                counts['impossible' if answer is None else 'possible'] += 1
            legal.cache_clear()
        print('general', n, len(graphs), counts['possible'], counts['impossible'], flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required')
    root_test(9)
    general_test(5)
