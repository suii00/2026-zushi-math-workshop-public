"""Check the paired cut estimates by exact play from the rules."""
from collections import Counter, deque
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_cut_residual import graphs  # Only the enumeration of connected graphs.


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def audit(n, edges, counts):
    full = (1 << n) - 1
    adj = {v: 0 for v in bits(full)}
    for i, j in edges:
        u, v = 1 << i, 1 << j
        adj[u] |= v
        adj[v] |= u

    def parts(board):
        while board:
            head = board & -board
            part = head
            while head:
                v = head & -head
                head -= v
                head |= adj[v] & board & ~part
                part |= head
            yield part
            board ^= part

    @cache
    def alpha(board):
        if not board:
            return 0
        v = board & -board
        return max(alpha(board ^ v), 1 + alpha(board & ~(v | adj[v])))

    def jumps(board, pegs):
        for b in bits(pegs):
            for a in bits(adj[b] & pegs):
                for c in bits(adj[b] & board & ~pegs):
                    yield pegs ^ (a | b | c)

    @cache
    def score(board, holes):
        pegs = board ^ holes
        return max((score(board, board ^ s) for s in jumps(board, pegs)),
                   default=pegs.bit_count())

    @cache
    def cost(board, y):
        q, dist = deque([board]), {board: 0}
        while q:
            pegs = q.popleft()
            base = dist[pegs]
            if all(not (adj[v] & pegs) for v in bits(pegs)):
                return base
            opts = list(jumps(board, pegs))
            if y & pegs:
                opts.append(pegs ^ y)
                opts.extend(pegs ^ y ^ x for x in bits(adj[y] & board))
            elif base < dist.get(pegs | y, n + 1):
                dist[pegs | y] = base
                q.appendleft(pegs | y)
            for s in opts:
                if base + 1 < dist.get(s, n + 1):
                    dist[s] = base + 1
                    q.append(s)
        raise AssertionError("no independent terminal state")

    def slack(board, y):
        return 2 * board.bit_count() - alpha(board) - 1 - 2 * cost(board, y)

    def profile(board, x):
        for h in parts(board):
            if h.bit_count() == 1:
                continue
            pairs = []
            for a in bits(adj[x] & h):
                for b in bits(adj[a] & h):
                    u, w = score(h, a), score(h, a | b)
                    assert u + w >= alpha(h)
                    pairs.append((a, b, u, w))
            yield h, pairs

    counts["graphs"] += 1
    for y in bits(full):
        counts["roots"] += 1
        s = slack(full, y)
        delta = alpha(full) - alpha(full ^ y)
        c = len(list(parts(full ^ y)))
        assert s >= 0
        bonus = sum(max(u+w-alpha(h) for _, _, u, w in pairs)
                    for h, pairs in profile(full ^ y, y))
        assert s >= c - 1 - delta + bonus
        for x in bits(adj[y]):
            if alpha(full ^ x) != alpha(full):
                continue
            a = next(p for p in parts(full ^ x) if p & y)
            other = full ^ x ^ a
            ell = sum(p.bit_count() == 1 for p in parts(other))
            rows = list(profile(other, x))
            q = len(rows)
            bound = slack(a, y) + ell
            if q:
                counts["odd" if q % 2 else "even"] += 1
                if q % 2:
                    bound += max(2 * max(u, w) - alpha(h)
                                 for h, pairs in rows for _, _, u, w in pairs)
                else:
                    bound += 2
            assert s >= bound
        if s == 0:
            counts["equality"] += 1
            assert adj[y].bit_count() == 1
            x = adj[y]
            assert 2 * score(full, y) == alpha(full) + 1
            assert 2 * score(full, x | y) == alpha(full) - 1
            if n == 2:
                continue
            h = full ^ y ^ x
            assert h.bit_count() >= 2 and list(parts(h)) == [h]
            assert alpha(h) % 2 == 0
            for a in bits(h & adj[x]):
                assert 2 * score(h, a) == alpha(h)
                for b in bits(h & adj[a]):
                    assert 2 * score(h, a | b) == alpha(h)
                    for t in bits(adj[x] & h & ~(a | b)):
                        assert 2 * score(h, a | b | t) <= alpha(h) - 2
            print("equality", n, y.bit_length()-1, edges)


if __name__ == "__main__":
    stats = Counter()
    for size, graph in graphs(7):
        audit(size, graph, stats)
    print(dict(sorted(stats.items())))
