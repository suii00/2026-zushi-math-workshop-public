"""問題13。一枝の比較と七点の木を加えた盤の原規則での照合。Python 3.12。"""

from collections import Counter
from heapq import heappop, heappush
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_cut_residual import graphs  # 同型を除いた入力盤のみ


def board(n, edges, root):
    bits = [1 << v for v in range(n)]
    e = {bits[u] | bits[v] for u, v in edges}
    p = bits[root]
    # 駒を取り去る場所、置く場所、h、P、A、D の順
    actions = [(0, p, 0, 1, 0, 0), (p, 0, 1, -1, 0, 1)]
    for q in bits:
        if p | q in e:
            actions.extend([(p | q, 0, 1, 0, 2, 0), (p, q, 1, 0, 0, 0)])
    for x, y, z in permutations(bits, 3):
        if x | y in e and y | z in e:
            actions.append((x | y, z, 1, 0, 1, 0))
    return e, (1 << n) - 1, actions


def columns(n, edges, root):
    """各 h と D の許否で、全ての終点上の P の最大値を出す。"""
    e, full, actions = board(n, edges, root)
    end = {s for s in range(full + 1) if not any(s & f == f for f in e)}
    moves = [[] for _ in range(full + 1)]
    for s in range(full + 1):
        for take, put, _, gain, _, d in actions:
            if s & (take | put) == take:
                moves[s].append((s ^ take ^ put, gain, d))
    for forbid in (False, True):
        table = []
        layer = {full: 0}
        for h in range(2*n + 1):
            # C は連続しない
            for s, value in list(layer.items()):
                if not s >> root & 1:
                    dest = s | (1 << root)
                    layer[dest] = max(layer.get(dest, -10*n), value+1)
            best = max((value for s, value in layer.items() if s in end), default=None)
            if best is not None:
                table.append((h, best))
            if h == 2*n:
                break
            after = {}
            for s, value in layer.items():
                for dest, gain, d in moves[s]:
                    if gain == 1 or (d and forbid):
                        continue
                    after[dest] = max(after.get(dest, -10*n), value+gain)
            layer = after
        yield [min(h + max(0, (p-q+1)//2) for h, q in table) for p in range(2*n+1)]


def whole(n, edges, root, p):
    """中心と七点の木を追加し、枝分解せずに最短路を解く。"""
    tree = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (3, 6)]
    all_edges = list(edges) + [(n, root)]
    for i in range(p):
        base = n+1+7*i
        all_edges.append((n, base))
        all_edges.extend((base+x, base+y) for x, y in tree)
    e, full, actions = board(n+1+7*p, all_edges, n)
    dist = {full: 0}
    todo = [(0, full)]
    while todo:
        a, s = heappop(todo)
        if dist[s] != a:
            continue
        if not any(s & f == f for f in e):
            return a
        for take, put, _, _, cost, _ in actions:
            z = s ^ take ^ put
            if s & (take | put) == take and (z not in dist or dist[z] > a+cost):
                dist[z] = a+cost
                heappush(todo, (a+cost, z))
    raise AssertionError("no terminal")


if __name__ == "__main__":
    stats = Counter()
    for n, edges in graphs(7):
        for root in range(n):
            free, pure = columns(n, edges, root)
            for p, (j, b) in enumerate(zip(free, pure)):
                assert j <= b <= j+1
                if b > j:
                    print("witness", n, edges, root, p, j, b)
                stats[b-j] += 1
                if p <= 1 and n <= 5:
                    assert whole(n, edges, root, p) == 3*p + b
                    stats["full"] += 1
    print("equal", stats[0], "strict", stats[1], "full", stats["full"])
