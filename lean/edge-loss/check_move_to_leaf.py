"""Root relocation and pendant neighbours. Direct independent 0-1 searches."""
from collections import Counter, deque
from itertools import combinations, permutations

def numbers(n, edges, x, need=0, empty=0):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    full = (1 << n)-1
    pairs = [(1 << a)+(1 << b) for a, b in edges]
    good = {s for s in range(full+1) if all(s & a != a for a in pairs)}
    alpha = max(s.bit_count() for s in good)
    jumps = [(1 << a | 1 << b, 1 << c) for b in range(n)
             for a, c in permutations(adj[b], 2)]
    root = 1 << x
    dist = {(full, 0): 0}
    queue = deque(dist)
    while queue:
        s, count = queue.popleft()
        m = dist[s, count]
        if s in good and not s & empty and count == need:
            return alpha, m, m+alpha-n

        def add(t, free=False, dl=False):
            k = t, min(need, count+dl)
            if dist.get(k, 1000) > m+(not free):
                dist[k] = m+(not free)
                (queue.appendleft if free else queue.append)(k)

        for ab, c in jumps:
            if s & (ab | c) == ab:
                add(s ^ ab ^ c)
        if s & root:
            add(s ^ root, dl=True)
            for u in adj[x]:
                v = 1 << u
                add(s ^ root ^ v, dl=not s & v)
        else:
            add(s | root, free=True)
    raise AssertionError('unreachable')


def connected(n, edges):
    todo = [0]
    for v in todo:
        for a, b in edges:
            if a == v and b not in todo:
                todo.append(b)
            if b == v and a not in todo:
                todo.append(a)
    return len(todo) == n


def run():
    shifts, leaves = Counter(), Counter()
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for m in range(1 << len(pairs)):
            a = [e for i, e in enumerate(pairs) if m >> i & 1]
            if not connected(n, a):
                continue
            _, cost, _ = numbers(n, a, 0)
            for r in range(1, 4):
                b = a+[(0, n+j) for j in range(r)]
                empty = (1 << (n+r))-(1 << n)
                _, fixed, _ = numbers(n+r, b, 0, empty=empty)
                paid = numbers(n, a, 0, need=r)[1]
                assert fixed == paid >= cost
                bare = numbers(n+r, b, 0)[1]
                assert bare == min(paid, numbers(n, a, 0, empty=1)[1])
                leaves[r, bare-cost] += 1
            base = a+[(0, n)]
            top, upper, d = numbers(n+1, base, n)
            for s in range(0, 1 << n, 2):
                g = base+[(j, n) for j in range(n) if s >> j & 1]
                alpha, actual, excess = numbers(n+1, g, 0)
                assert actual <= upper and excess <= d and alpha <= top
                shifts[upper-actual] += 1
    print("moves", shifts.total(), sorted(shifts.items()))
    print("leaves", leaves.total(), sorted(leaves.items()))


def examples():
    def graph(spec):
        return [(ord(a)-97, ord(b)-97) for a, b in spec.split()]

    def omit(n, edges, y):
        return numbers(n-1, [(a-(a > y), b-(b > y)) for a, b in edges
                             if y not in (a, b)], 0)

    path = graph("ab bd cd")
    print("cut", numbers(4, path, 0), numbers(4, path, 1))
    square = graph("ab ad cd bc")
    print("same", numbers(4, square, 0), numbers(4, square[:-1], 0),
          numbers(4, square[:-1], 1))
    long = graph("ab bc bd be bg cg dh dj ef hi ik")
    print("two", numbers(11, long, 0), omit(11, long, 2))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Keep assertions enabled')
    examples()
    run()
