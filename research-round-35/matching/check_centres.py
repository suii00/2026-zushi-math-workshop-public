"""独立な終点を原規則の費用順に列挙し、二つの強化の限界を調べる。"""

from itertools import permutations


def verify(n, edges, marked, fixed):
    full = (1 << n) - 1
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    root = 1  # 頂点 0 のビット
    occupied = [1 << x | 1 << y for x, y in edges]
    jumps = [(1 << x | 1 << y, 1 << z)
             for y in range(n) for x, z in permutations(adj[y], 2)]
    paid = jumps + [(root, 0)]
    for v in adj[0]:
        paid.extend(((root | 1 << v, 0), (root, 1 << v)))

    ends = {s for s in range(full + 1)
            if all(s & e != e for e in occupied)}
    tau = n - max(map(int.bit_count, ends))
    forbidden = sum(1 << v for v in fixed)
    centres = sum(1 << v for v in marked)
    budget = tau + n // 5
    seen, level = set(), {full}
    records = []
    for h in range(budget + 2):
        # C のみを続けるなら高々一回。新しく達した配置だけを次へ渡す。
        level = (level | {s | root for s in level}) - seen
        seen.update(level)
        for s in level & ends:
            if not s & forbidden:
                records.append((h, s))
        level = {(s ^ take) | put for s in level for take, put in paid
                 if s & take == take and not s & put}

    single = [min(h for h, s in records if not s >> v & 1) for v in marked]
    both = min(h for h, s in records if not s & centres)
    price = [min(h + c * (s & centres).bit_count() for h, s in records)
             for c in (0, 1, 2)]
    assert single == [budget] * len(marked)
    assert price == [budget, budget + 1, budget + 1] and both == budget + 1
    print(n, tau, budget, single, both, price)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    verify(9, [(i, i+1) for i in range(6)] + [(4, 7), (7, 8)], [5, 7], [])
    verify(14, [(i, i+1) for i in range(8)] + [(3, 9)]
           + [(i, i+1) for i in range(9, 13)], [1, 5, 10], [3])
