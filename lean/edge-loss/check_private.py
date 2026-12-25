"""Replay the construction from every admissible state after play on C.
Python 3.12. The vertices of C come first, followed by the target sets.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement


def boards(spec):
    groups, targets = [], []
    n = sum(r for r, _ in spec)
    first, last = 0, n
    for r, t in spec:
        groups.append(list(range(first, first+r)))
        targets.append(list(range(last, last+t)))
        first += r
        last += t
    possible = [(x, y) for i, j in combinations(range(len(spec)), 2)
                for x in groups[i] for y in groups[j]]
    base = [set() for _ in range(last)]
    for row, goal in zip(groups, targets):
        for x in row:
            for y in row+goal:
                if x != y:
                    base[x].add(y)
                    base[y].add(x)
    for bits in range(1 << len(possible)):
        if bits.bit_count() < len(spec)-1:
            continue
        adj = [s.copy() for s in base]
        for k, (x, y) in enumerate(possible):
            if bits >> k & 1:
                adj[x].add(y)
                adj[y].add(x)
        seen = [0]
        for v in seen:
            seen.extend(adj[v] - set(seen))
        if len(seen) == last:
            yield groups, targets, adj, n


def replay(groups, targets, adj, n, init, counts):
    p = init | set(range(n, len(adj)))
    def jump(a, b, c):
        if (a == b or c not in adj[b] or a not in adj[b] or a not in p
                or b not in p or c in p):
            raise ValueError((groups, targets, adj, init, p, (a, b, c)))
        p.remove(a)
        p.remove(b)
        p.add(c)
        counts["jumps"] += 1

    indices = range(len(groups))
    private = [v[0] for v in targets]
    heavy = {i for i in indices if len(groups[i]) > 1 and len(targets[i]) > 1}
    present = {i: x for i in indices for x in groups[i] if x in init}
    # A thin group is treated as if it had just one target throughout.
    live = set(present) - heavy
    links = {i: [(j, x) for j in indices if i != j
                 for x in groups[j] if x in adj[present[i]]] for i in live}
    for i in sorted(live):
        if i not in live:
            continue
        for j, d in links[i]:
            if j in live:
                live -= {i, j}
                jump(private[i], present[i], d)
                jump(private[j], d, present[i])
                counts["two live"] += 1
                break
    buckets = [[] for _ in indices]
    final = set()
    for i in sorted(live):
        if links[i]:
            j, d = links[i][0]
            if j in live:
                raise ValueError("matching was not maximal")
            buckets[j].append((i, d))
        else:
            final.add(i)
    for j, requests in enumerate(buckets):
        while len(requests) > 1:
            i, a = requests.pop()
            k, b = requests.pop()
            jump(private[i], present[i], a)
            if a == b:
                jump(present[k], a, present[i])
                counts["same hole"] += 1
            else:
                jump(private[k], present[k], b)
                jump(a, b, present[k])
                counts["different holes"] += 1
        if requests:
            i, d = requests[0]
            jump(private[i], present[i], d)
            r = present.get(j, private[j])
            jump(r, d, present[i])
            counts["one donor"] += 1

    for j in sorted(heavy):
        if j in present and present[j] in p:
            d = next(x for x in groups[j] if x not in p)
            jump(private[j], present[j], d)
            jump(targets[j][1], d, private[j])
            counts["large group"] += 1

    for i in sorted(final):
        d = next(x for x in groups[i] if x not in p)
        jump(private[i], present[i], d)
        counts["no outward edge"] += 1

    for i in sorted(final):
        if private[i] in p:
            continue
        d = next((x for x in groups[i] if x in p), None)
        if d is not None and adj[d] & p:
            jump(min(adj[d] & p), d, private[i])
            counts["final conflict"] += 1
    for i in indices:
        if len(groups[i]) == 1 and len(targets[i]) >= 2:
            if groups[i][0] in p:
                jump(targets[i][1], groups[i][0], private[i])
                counts["additional leaf"] += 1

    bound = sum(2*(len(targets[i])-1) if i in heavy else 1+2*max(0, len(targets[i])-2)
                for i in indices)
    if any(adj[x] & p for x in p) or 2*len(p) < bound:
        raise ValueError((groups, targets, adj, init, p, bound))


def main():
    counts = Counter()
    for n in range(2, 6):
        types = [(r, t) for r in range(1, n) for t in (1, 2, 3) if t < 3 or r == 1]
        for m in range(2, n+1):
            for spec in combinations_with_replacement(types, m):
                if sum(r for r, _ in spec) != n:
                    continue
                for groups, targets, adj, size in boards(spec):
                    counts["boards"] += 1
                    for mask in range(1, 1 << n):
                        init = {i for i in range(n) if mask >> i & 1}
                        if not any(adj[x] & init for x in init):
                            replay(groups, targets, adj, size, init, counts)
                            counts["states"] += 1
        print(n, dict(counts), flush=True)


if __name__ == "__main__":
    main()
