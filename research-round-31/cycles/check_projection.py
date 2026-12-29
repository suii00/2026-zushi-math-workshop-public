"""All multiset lifts length 0..3 on labelled rooted graphs through 5 sites."""
from itertools import combinations, permutations


def edgesets(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(2**len(pairs)):
        e = {1 << a | 1 << b for k, (a,b) in enumerate(pairs) if mask >> k & 1}
        s = 1
        for _ in range(n):
            for edge in e:
                if edge & s:
                    s |= edge
        if s+1 == 1 << n:
            yield e


def test(n, edges, bound):
    points = tuple(1 << i for i in range(n))
    ports = tuple(i for i in points[1:] if 1 | i in edges)
    local = set()
    for i in ports:
        local.add(('D', 0, i))
        local.add(('C', i, 0))
        for j in points[1:]:
            if i | j in edges:
                local.add(('U', 0, i | j))
            if i | j in edges or i != j and j in ports:
                local.add(('L', j, i))
    for i,j,k in permutations(points[1:], 3):
        if i | j in edges and j | k in edges:
            local.add(('O', i, j | k))

    # Original masks in pegs, ordered as consumed, produced.
    table = {}
    for i,j,k in permutations(points, 3):
        if i | j in edges and j | k in edges:
            kind = 'U' if k == 1 else 'L' if 1 in (i,j) else 'O'
            table[kind, k & ~1, (i | j) & ~1] = (i | j, k)
    for x in points[1:]:
        if x | 1 in edges:
            table['D', 0, x] = (1 | x, 0)
            table['C', x, 0] = (1, x)
    assert table.keys() == local

    def legal(moves, goal):
        layer = {0: sum(points)}
        for _ in moves:
            after = {}
            for mask, s in layer.items():
                for i, (a,b) in enumerate(moves):
                    if not mask >> i & 1 and s & a == a and not s & b:
                        dst = s ^ a ^ b
                        assert after.setdefault(mask | 1 << i, dst) == dst
            layer = after
        if not layer:
            return False
        assert set(layer.values()) == {goal}
        return True

    seen = set()
    def words(h, w):
        sig = tuple(sorted(w))
        if sig in seen:
            return
        seen.add(sig)
        yield h,w
        if len(w) < bound:
            for t,a,b in local:
                if h & a == a and not b & h:
                    yield from words(h ^ a ^ b, w+[(t,a,b)])

    def marked(seq, s=0, good=False):
        if not seq:
            return good
        return any(marked(seq[:i]+seq[i+1:],s ^ x ^ y,
                          good if t == 'O' else t in 'CL')
                   for i,(t,x,y) in enumerate(seq) if s & x == x and not s & y)

    samples = attempts = strict = 0
    for holes, w in words(0, []):
        d = sum(t == 'D' for t,x,y in w)
        q = sum(t == 'U' for t,x,y in w)
        e = sum(t in 'CDL' for t,x,y in w)
        reachable = sum(points[1:]) ^ holes
        for _ in range(n):
            for t,x,y in w:
                if t == 'O' and x & reachable:
                    reachable |= y
        no_return = not any(t in 'CL' and x & reachable for t,x,y in w)
        assert marked(w) != no_return
        for s in [0,1]:
            samples += 1
            P = e-q-s
            initial = int(q+e+s > 0)
            basic = max(0, -P, initial-d)
            extra = int(s == 1 and e > d and no_return)
            r = max(0, -P, initial+extra-d)
            strict += int(r > basic)
            for D in range(max(-P,0), r+2):
                attempts += 1
                moves = [table[m] for m in w]+[(1,0)]*D+[(0,1)]*(D+P)
                assert legal(moves,sum(points)^holes^s) == (D >= r)
    return samples,attempts,strict


if __name__ == '__main__':
    for n in range(1,6):
        rows = [test(n, edges, 3) for edges in edgesets(n)]
        print(n,len(rows),*(sum(c) for c in zip(*rows)),flush=True)
