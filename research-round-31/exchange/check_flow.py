"""Two unit flows versus all legal orders, then local exchanges. Python 3.12."""
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations


def network(n, moves, target):
    # Hole configurations. Auxiliary node n = source, n+1 = final slack.
    source, slack = n, n+1
    cap = defaultdict(Counter)
    cap[source][slack] = 1
    need = set()
    for i in range(n):
        if not target >> i & 1:
            cap[slack][i] = 2
    for j, ((_, v, out), r) in enumerate(Counter(moves).items(), n+2):
        if v != -1:
            need.add(v)
        cap[v if v != -1 else source][j] = r
        for w in out:
            cap[j][w] = 2
    for goal in need:
        residual = defaultdict(Counter, {i: row.copy() for i, row in cap.items()})
        for _ in range(2):
            q, pred = deque([source]), {source: None}
            while q and goal not in pred:
                v = q.popleft()
                for w, r in residual[v].items():
                    if r and w not in pred:
                        pred[w] = v
                        q.append(w)
            if goal not in pred:
                return False
            w = goal
            while w != source:
                v = pred[w]
                residual[v][w] -= 1
                residual[w][v] += 1
                w = v
    return True


@cache
def play(moves):
    # Direct peg rules, working backwards from the last move of an order.
    # Bit 1 is occupied. Initially all bits are 1, including unused high bits.
    if not moves:
        return -1
    for i, (name, v, out) in enumerate(moves):
        if i and moves[i] == moves[i-1]:
            continue
        s = play(moves[:i]+moves[i+1:])
        if s is None:
            continue
        take = sum(1 << u for u in out)
        land = 0 if v < 0 else 1 << v
        if s & take == take and not s & land:
            return s ^ take ^ land
    return None


def check(n, edges, limit):
    ns = {v for u, v in edges if not u}
    es = {frozenset(e) for e in edges}
    c, d = ('C', 0, ()), ('D', -1, (0,))
    supply = lambda v: ('U', -1, (0, v))
    slide = lambda v: ('L', v, (0,))
    labels = [c, d]+[supply(v) for v in ns]+[slide(v) for v in ns]
    labels += [('O', u, (v, w)) for u, v, w in permutations(range(n), 3)
               if {u, v} in es and {v, w} in es]
    counts = Counter()
    play.cache_clear()
    for k in range(limit+1):
        for seq in combinations_with_replacement(sorted(labels), k):
            totals = [0]*n
            for _, p, out in seq:
                if p >= 0:
                    totals[p] -= 1
                for v in out:
                    totals[v] += 1
            if any(x not in (0, 1) for x in totals):
                continue
            holes = sum(x << i for i, x in enumerate(totals))
            ok = network(n, seq, holes)
            assert (play(seq) is not None) == ok
            counts['legal' if ok else 'blocked'] += 1
            if not ok or d not in seq:
                continue
            pegs = ~holes
            assert play(seq) == pegs

            def change(label, old, new, end=pegs):
                bag = list(seq)
                for a in old:
                    bag.remove(a)
                assert play(tuple(sorted(bag+new))) == end
                counts[label] += 1

            for a in set(seq):
                if a[0] == 'O':
                    _, u, (v, w) = a
                    if not v:
                        change('over', [d, a], [slide(u), supply(w)])
                    if not u and w in ns:
                        change('triangle', [d, a], [supply(v), supply(w), c, c])
            if pegs & 1 and c in seq and any(a[0] == 'U' for a in seq):
                change('cancel', [d, c], [])
            if any(pegs >> i & pegs >> j & 1 for i, j in edges):
                continue
            if pegs & 1:
                if seq.count(d) >= 2:
                    for v in ns:
                        change('pair', [d, d], [supply(v), slide(v)])
                continue
            adj = [v for v in ns if pegs >> v & 1]
            if not adj:
                change('append', [], [c], pegs | 1)
            elif len(adj) == 1:
                v, = adj
                change('swap', [d], [supply(v), c], pegs ^ 1 ^ (1 << v))
            else:
                bad = 0
                for v in adj:
                    bag = list(seq)
                    bag.remove(d)
                    bad += play(tuple(sorted(bag+[supply(v)]))) != pegs ^ (1 << v)
                assert bad <= 1
                counts['several'] += 1
    return counts


for size, length in [(2, 8), (3, 7), (4, 5)]:
    totals = Counter()
    pairs = list(combinations(range(size), 2))
    for mask in range(1 << len(pairs)):
        totals += check(size, [e for i, e in enumerate(pairs) if mask >> i & 1], length)
    print(size, length, *sorted(totals.items()))
