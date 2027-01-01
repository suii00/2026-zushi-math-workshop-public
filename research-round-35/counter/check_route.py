"""Replay the jumps in Route.md, including the vertex off the long path."""
from itertools import combinations


class Game:
    def __init__(self, adj, root, first=None):
        self.adj = adj
        self.pegs = set(adj)
        self.pegs.remove(root)
        if first is not None:
            assert first in adj[root]
            self.pegs.remove(first)
        self.cost = 1

    def jump(self, start, over, end):
        assert start != end and {start, end} <= self.adj[over]
        assert start in self.pegs and over in self.pegs and end not in self.pegs
        self.pegs.difference_update((start, over))
        self.pegs.add(end)
        self.cost += 1


def path(k, white, bare):
    # Black vertices are 0,...,k-1. Each new vertex is white.
    adj = {i: set() for i in range(k)}

    def add(*neighbours):
        w = len(adj)
        adj[w] = set(neighbours)
        for b in neighbours:
            adj[b].add(w)
        return w

    root = add(0) if white else 0
    outs = {}
    for i in range(k - 1):
        if i in bare:
            adj[i].add(i + 1)
            adj[i + 1].add(i)
        else:
            outs[i] = add(i, i + 1)
    for i in range(k):
        while sum(w >= k for w in adj[i]) < 2:
            w = add(i)
            outs.setdefault(i, w)
        assert i in outs
    game = Game(adj, root, None if white else outs[0])
    if white:
        game.jump(outs[0], 0, root)
    for i in range(1, k):
        if i - 1 in bare:
            game.jump(outs[i], i, i - 1)
            r, = [w for w in adj[i - 1] if w >= k and w != outs[i - 1]]
            game.jump(r, i - 1, outs[i - 1])
        else:
            game.jump(outs[i], i, outs[i - 1])
    assert game.cost == k + white + len(bare)
    assert not game.pegs.intersection(range(k))
    return len(adj) - 5 * (game.cost - k) - 2 * (1 - white)


def circuit(k, link):
    # Alternating path 0,...,2k-1. Add a leaf at the end and one
    # black vertex c. For link=2k, attach c to the leaf itself.
    c, w = 2 * k + 1, 2 * k + 2
    adj = {i: set() for i in range(w + 1)}
    edges = [(i, i + 1) for i in range(2 * k)]
    edges += [(link, c), (c, w), (2 * k - 1, w)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    game = Game(adj, 0)
    for i in range(1, 2 * k - 1, 2):
        game.jump(i + 1, i, i - 1)
    if link == 2 * k:
        game.jump(link, 2 * k - 1, 2 * k - 2)
        game.jump(w, c, link)
    else:
        game.jump(w, 2 * k - 1, 2 * k - 2)
        game.jump(link, c, w)
    assert not game.pegs.intersection(range(1, w, 2))
    assert game.cost == k + 2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    paths = long = loops = 0
    for k in range(1, 17):
        for white in (0, 1):
            for m in range(k):
                distance = 2 * k - 2 + white - m
                if k > 9 and distance < 29:
                    continue
                for bare in combinations(range(k - 1), m):
                    margin = path(k, white, bare)
                    paths += 1
                    if distance >= 29:
                        assert margin >= 0
                        long += 1
        for link in range(0, 2 * k + 1, 2):
            circuit(k, link)
            loops += 1
    print("paths", paths, "long", long, "circuits", loops)
