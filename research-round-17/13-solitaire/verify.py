"""Reproduce the constructive bound and check the Hamiltonian criterion.
Needs only Python 3.9+. The proofs are independent of these tests.
"""
from itertools import combinations
from functools import lru_cache
from random import Random
from pathlib import Path

if not __debug__:
    raise SystemExit('Run without -O')


def check_replacement():
    """Read the three Hamilton paths directly from the proof of Theorem 5."""
    edges = [(i,(i+1)%10) for i in range(10)]
    edges += [(i,10+i) for i in range(10)]
    edges += [(10+i,10+(i+2)%10) for i in range(10)]
    adj = adjacency(20, edges)
    assert all(len(set(row)) == 3 for row in adj)
    for v, row in enumerate(adj):
        for a,b in combinations(row, 2):
            assert a not in adj[b] and set(adj[a]) & set(adj[b]) == {v}
    md = Path(__file__).with_name('subdivision.md').read_text(encoding='utf-8')
    body = md.split('```text\n')[1].split('```')[0]
    pairs = set()
    for line in body.splitlines():
        path = list(map(int, line.split()))
        assert sorted(path) == list(range(1,20))
        assert all(b in adj[a] for a,b in zip(path, path[1:]))
        pairs.add(tuple(sorted([path[0],path[-1]])))
    assert pairs == set(combinations(sorted(adj[0]), 2))
    print("Cubic replacement: no 3- or 4-cycles; all three terminal pairs verified.")


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def subdivide(n, edges):
    return adjacency(n + len(edges), [(x, n + i) for i, e in enumerate(edges) for x in e])


def construct(n, edges):
    """Return initial hole, legal jumps, terminal peg set. None if disconnected."""
    m = len(edges)
    adj = adjacency(n, edges)
    sub = subdivide(n, edges)
    idx = {tuple(sorted(e)): i + n for i, e in enumerate(edges)}
    def y(u,v): return idx[tuple(sorted((u,v)))]
    root = next((v for v in range(n) if len(adj[v]) == 1), 0)
    child = [[] for _ in range(n)]
    parent = {root: None}
    def dfs(v):
        for w in adj[v]:
            if w not in parent:
                child[v].append(w)
                parent[w] = v
                dfs(w)
    dfs(root)
    if len(parent) < n:
        return None
    # Maximize number of 1's over the subtree for either root label.
    @lru_cache(None)
    def best(v, b):
        scores = sorted(((best(w, 1) - best(w, 0)) for w in child[v]), reverse=True)
        return b + sum(best(w,0) for w in child[v]) + sum(scores[:(len(scores)+b)//2])
    def order(v):
        return sorted(child[v], key=lambda w: best(w,1) - best(w,0), reverse=True)
    odd = len(child[root]) % 2
    hole = order(root)[0] if odd else root
    pegs = set(range(n + m)) - {hole}
    jumps = []
    def play(x,z,w):
        assert x in pegs and z in pegs and w not in pegs
        assert x in sub[z] and w in sub[z]
        jumps.append((x,z,w))
        pegs.remove(x)
        pegs.remove(z)
        pegs.add(w)
    def visit(v,b):
        children = order(v)
        k = (len(children)+b)//2
        ones, zeros = children[:k], children[k:]
        if v == root:
            if b:
                w = ones[0]
                play(v,y(v,w),w)
                ones = ones[1:]
        else:
            e = y(v, parent[v])
            assert (v in pegs) == bool(b) and (e in pegs) == (not b)
            if b:
                if children:
                    w = ones[0]
                    play(y(v,w),v,e)
                    ones = ones[1:]
                else:
                    if len(adj[v]) >= 2:
                        w = next(x for x in adj[v] if x != parent[v])
                        play(y(v,w),v,e)
                    return
        for a,c in zip(zeros,ones):
            play(a,y(v,a),v)
            play(y(v,c),v,y(v,a))
        assert len(zeros) - len(ones) in (0,1)
        if len(zeros) > len(ones):
            assert v != root
            a = zeros[-1]
            play(a,y(v,a),v)
            play(e,v,y(v,a))
        for j,w in enumerate(children):
            visit(w, int(j<k))
    visit(root,odd)
    assert sum(z>=n for x,z,w in jumps) <= n//2
    assert all(w not in pegs for v in pegs for w in sub[v])
    assert len(pegs) >= max(n,m)-n//2
    return hole,jumps,pegs


def exact(n, edges):
    """Direct game search at threshold m−1, independent of the constructive proof."""
    adj = subdivide(n, edges)
    N = len(adj)
    moves = [(1<<x | 1<<v, 1<<w) for v in range(N) for x in adj[v] for w in adj[v] if x!=w]
    @lru_cache(None)
    def wins(pegs):
        if bin(pegs).count('1') < len(edges)-1:
            return False
        terminal = True
        for source, dest in moves:
            if pegs & source == source and not pegs & dest:
                terminal = False
                if wins(pegs ^ source ^ dest):
                    return True
        return terminal
    return any(wins(((1<<N)-1) ^ (1<<v)) for v in range(N))


def has_path(n,edges):
    adj = adjacency(n,edges)
    def visit(v,S):
        return len(S) == n or any(visit(w, S|{w}) for w in adj[v] if w not in S)
    return any(visit(v,{v}) for v in range(n))


def check():
    check_replacement()
    count = 0
    exact_yes = 0
    for n in range(2,7):
        choices = list(combinations(range(n), 2))
        for mask in range(1<<len(choices)):
            edges = [e for i,e in enumerate(choices) if mask>>i & 1]
            if construct(n,edges) is None:
                continue
            count += 1
            if n<=5 and min(map(len,adjacency(n,edges)))>=3:
                assert exact(n,edges) == has_path(n,edges)
                exact_yes += 1
    print("Constructive lower bound, all connected labeled H on 2..6 vertices:",count)
    print("Exact game test vs Hamiltonian path, minimum degree 3, 4..5 vertices:",exact_yes)
    rng = Random(1307)
    for n in range(7,107):
        for _ in range(20):
            edges = {(rng.randrange(v),v) for v in range(1,n)}
            for i in range(rng.randrange(n*3)):
                edges.add(tuple(sorted(rng.sample(range(n),2))))
            edges = sorted(edges)
            rng.shuffle(edges)
            assert construct(n,edges)
    print("Random constructions, 7..106 vertices:",2000)


if __name__=="__main__":
    check()
