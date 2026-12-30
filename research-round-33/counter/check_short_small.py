"""問題13　全手の最短路、初手だけ根を使う最短路、追加辺の一括判定の照合。"""

from collections import deque
from itertools import combinations, permutations


def distances(n, edges, unrestricted):
    """ビット 0 が根。満杯から全配置への 0–1 最短路を求める。"""
    points = [1 << i for i in range(n)]
    triples = [(u | v, w) for u, v, w in permutations(points, 3)
               if u | v in edges and v | w in edges]
    other = [e ^ 1 for e in edges if e & 1]
    full = (1 << n) - 1
    dist = [10**6] * (full + 1)
    dist[full] = 0
    queue = deque([full])

    def relax(target, cost):
        if dist[target] > d + cost:
            dist[target] = d + cost
            if cost:
                queue.append(target)
            else:
                queue.appendleft(target)

    while queue:
        mask = queue.popleft()
        d = dist[mask]
        for pair, hole in triples:
            if mask & pair == pair and not mask & hole:
                relax(mask ^ pair ^ hole, 1)
        if not unrestricted and mask != full:
            continue
        if not mask & 1:
            relax(mask | 1, 0)
            continue
        relax(mask ^ 1, 1)
        for neighbour in other:
            if mask & neighbour:
                relax(mask ^ 1 ^ neighbour, 1)
            else:
                relax((mask ^ 1) | neighbour, 1)
    return dist


def independent(n, edges):
    return [p for p in range(1 << n) if all(p & e != e for e in edges)]


def labelled(n):
    pairs = [a | b for a, b in combinations((1 << i for i in range(n)), 2)]
    connected = equal = improved = 0
    for choice in range(1 << len(pairs)):
        edges = {e for i, e in enumerate(pairs) if choice >> i & 1}
        reached = 1
        for _ in range(n - 1):
            for edge in edges:
                if reached & edge:
                    reached |= edge
        if reached.bit_count() != n:
            continue
        connected += 1
        sets = independent(n, edges)
        a = max(p.bit_count() for p in sets)
        values = []
        for full in (True, False):
            dist = distances(n, edges, full)
            values.append(min(dist[p] for p in sets))
        m, restricted = values
        assert m <= restricted <= n - a + n // 5
        equal += 5 * (m + a - n) == n
        improved += m < restricted
    print("labelled", n, connected, equal, improved)


def parts(size, earlier):
    """子の番号の多重集合から、根を足す前の森を作る。"""
    if size == 0:
        yield ()
        return
    for number, (weight, _) in enumerate(earlier):
        if weight > size:
            break
        for rest in parts(size - weight, earlier[: number + 1]):
            yield (number,) + rest


def interval(n, children, earlier):
    required, optional = set(), []

    def add(node, branch, ancestors):
        end = node + 1
        for child in branch:
            required.add((1 << node) | (1 << end))
            optional.extend((1 << a) | (1 << end) for a in ancestors)
            end = add(end, earlier[child][1], ancestors + (node,))
        return end

    assert add(0, children, ()) == n
    sets = independent(n, required)
    dist = distances(n, required, False)
    obstacles, protect = {}, {}
    for p in sets:
        obstacles[p] = protect[p] = 0
        for j, e in enumerate(optional):
            if p & e == e:
                obstacles[p] |= 1 << j
                protect[p] |= e

    predicted = max(i.bit_count() + min(dist[p] for p in sets if protect[p] & ~i == 0)
                    for i in sets)
    actual = 0
    count = 1 << len(optional)
    for chosen in range(count):
        valid = [p for p in sets if not obstacles[p] & chosen]
        actual = max(actual, max(p.bit_count() for p in valid) + min(dist[p] for p in valid))
    assert actual == predicted
    return count, predicted > n + n // 5


def trees():
    earlier = [(1, ())]
    for n in range(2, 8):
        current = list(parts(n - 1, earlier))
        count = needs_edges = 0
        for branch in current:
            ways, fails = interval(n, branch, earlier)
            count += ways
            needs_edges += fails
        print("interval", n, len(current), count, needs_edges)
        earlier.extend((n, branch) for branch in current)


def rooted_counts():
    """根の子部分木の多重集合から得られる母関数の係数。"""
    rooted, weight = [0, 1], [0]
    for k in range(1, 21):
        weight.append(sum(d * rooted[d] for d in range(1, k + 1) if k % d == 0))
        total = sum(weight[j] * rooted[k + 1 - j] for j in range(1, k + 1))
        assert total % k == 0
        rooted.append(total // k)
    print("rooted", *rooted[1:])


if __name__ == "__main__":
    for size in range(2, 7):
        labelled(size)
    trees()
    rooted_counts()
