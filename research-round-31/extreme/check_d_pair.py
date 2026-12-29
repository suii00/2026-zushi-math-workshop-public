"""全ての有料手数ごとに、w と、その最大化後の D を直接求める。"""

from itertools import combinations


def boards(n):
    edges = tuple(combinations(range(n), 2))
    for bits in range(1 << len(edges)):
        adj = [set() for _ in range(n)]
        for k, (i, j) in enumerate(edges):
            if bits >> k & 1:
                adj[i].add(j)
                adj[j].add(i)
        seen = {0}
        while True:
            nxt = seen.union(*(adj[i] for i in seen))
            if seen == nxt:
                break
            seen = nxt
        if len(seen) == n:
            yield adj


def paid(adj, pos, allow_d):
    if 0 in pos:
        if allow_d:
            yield pos - {0}, 1
        for i in adj[0]:
            yield pos ^ {0, i}, 0  # U または L
    for i in pos:
        for j in pos & adj[i]:
            for k in adj[j] - pos:
                yield pos ^ {i, j, k}, 0


def solve(adj, allow_d=True):
    full = frozenset(range(len(adj)))
    layer = {full: (0, 0)}
    records = []
    # 同じ配置と同じ有料手数では (w,D) の辞書順最大だけを残せる。
    for h in range(len(adj) + 3):
        for s, (w, d) in list(layer.items()):
            if 0 not in s:
                z = s | {0}
                layer[z] = max(layer.get(z, (w, d)), (w + 1, d))
        score = {}
        next_layer = {}
        for pos, (w, d) in layer.items():
            if all(not (adj[i] & pos) for i in pos):
                score[pos] = (w, d)
            for new, hit in paid(adj, pos, allow_d):
                value = (w - hit, d + hit)
                next_layer[new] = max(next_layer.get(new, value), value)
        if score:
            best = max(z[0] for z in score.values())
            for pos, (w, d) in score.items():
                if w == best:
                    assert d <= 1
                    assert not d or 0 in pos
            records.append((h, best))
        layer = next_layer
    return records


def run():
    for n in range(2, 6):
        graphs = prices = different = 0
        for adj in boards(n):
            records = solve(adj)
            m, w = records[0]
            minus = solve(adj, False)[0][0]
            assert m <= minus <= m + 1 and w >= -1
            graphs += 1
            prices += len(records)
            different += m != minus
        print(n, graphs, prices, different)
    sender = [{1}, {0, 2, 3}, {1, 4}, {1}, {2}]
    assert solve(sender)[0] == (2, -1) and solve(sender, False)[0][0] == 3
    path = [{1}, {0, 2}, {1}]
    reach = {(frozenset(range(3)), 0)}
    for h in range(4):
        reach |= {(s | {0}, d) for s, d in reach if 0 not in s}
        if h < 3:
            assert all(s for s, _ in reach)
        else:
            assert min(d for s, d in reach if not s) == 2
        reach = {(z, d + k) for s, d in reach for z, k in paid(path, s, True)}
    print("sender and fixed target checked")


if __name__ == "__main__":
    run()
