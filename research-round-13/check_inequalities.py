"""Random plays on the tree T = G(m; l) - ab. For every play (run to a terminal state) check the
intermediate inequalities (b), (c), (d), (A), (B) and the final bound 7P <= 7L + 24 - 2m of
edge-deletion.md.  This is a sanity check of the bookkeeping, not a proof."""
import random, sys
def play(m, ls, rng, greedy):
    # vertices: 'a','b','d', branches ('u',i), leaves ('l',i,j)
    hub = lambda i: 'a' if i < m else 'b'
    adj = {'a': ['d'], 'b': ['d'], 'd': ['a', 'b']}
    for i, l in enumerate(ls):
        u = ('u', i); adj[u] = [hub(i)]; adj[hub(i)].append(u)
        for j in range(l):
            adj[('l', i, j)] = [u]; adj[u].append(('l', i, j))
    V = list(adj); peg = {v: True for v in V}; peg[rng.choice(V)] = False
    kind = lambda v: 'h' if v in ('a', 'b') else 'd' if v == 'd' else v[0]
    x = dict.fromkeys(['1', '2a', '2b', '3', '4a', '4b', '5'], 0)
    U0 = sum(peg[v] for v in V if kind(v) == 'u'); Phi0 = sum(peg[v] for v in V if kind(v) != 'u')
    while True:
        moves = [(p, q, r) for q in V if peg[q] for p in adj[q] if peg[p] for r in adj[q] if not peg[r]]
        if not moves: break
        def typ(mv):
            p, q, r = mv; k = (kind(p), kind(q), kind(r))
            return {('l','u','l'):'1', ('l','u','h'):'2a', ('h','u','l'):'2b', ('u','h','u'):'3',
                    ('u','h','d'):'4a', ('d','h','u'):'4b', ('h','d','h'):'5'}[k]
        if greedy and rng.random() < 0.9:
            good = [mv for mv in moves if typ(mv) in ('1', '2a', '2b', '4a')]
            if good: moves = good
        mv = rng.choice(moves); x[typ(mv)] += 1; p, q, r = mv; peg[p] = peg[q] = False; peg[r] = True
    L = sum(ls); P = sum(peg.values()); Uf = sum(peg[v] for v in V if kind(v) == 'u')
    Lam = sum(peg[v] for v in V if kind(v) == 'l'); H = P - Uf - Lam
    lam = x['3'] + 2 * x['4b'] + x['5']; R = x['1'] + x['2a'] + x['2b'] + x['4a']
    assert all(not (peg[v] and peg[w]) for v in V for w in adj[v]), 'terminal state not independent'
    assert P == Phi0 - lam + Uf and Uf == U0 - R + x['4b'], '(a)'
    assert x['1'] + x['2b'] <= 1 + x['3'] + x['4b'], '(b)'
    assert x['4a'] <= 1 + x['4b'] + x['5'], '(c)'
    assert x['2a'] <= 2 + x['2b'] + x['3'] + x['4a'] + x['4b'], '(d)'
    assert R <= 6 + 3 * x['3'] + 5 * x['4b'] + 2 * x['5'], '(e)'
    assert 3 * P <= 3 * L + 16 - 2 * m + 4 * Uf, '(A)'
    assert P <= L + 2 - Uf, '(B)'
    assert 7 * P <= 7 * L + 24 - 2 * m, 'final'
    return L + 1 - P
rng = random.Random(20261202); n = 0; best = {}
for trial in range(int(sys.argv[1]) if len(sys.argv) > 1 else 60000):
    m = rng.randint(1, 14); ls = [rng.randint(2, 4) for _ in range(2 * m)]
    gap = play(m, ls, rng, trial % 2 == 0); n += 1
    best[m] = min(best.get(m, 10**9), gap)
print('plays checked:', n, ' all inequalities held')
print('smallest (L+1 - P) seen per m (random play, upper bound on the true gap only if optimal):', dict(sorted(best.items())))
