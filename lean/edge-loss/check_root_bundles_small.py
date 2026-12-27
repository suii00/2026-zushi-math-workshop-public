"""Independent direct hand counts for the estimate in RootBundles.md."""

from collections import Counter
from functools import cache

from check_move_to_leaf import numbers
from check_rank_three_small import graphs


def cuts(n, edges, stats, equality):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)

    @cache
    def data(mask, root):
        keep = [j for j in range(n) if mask >> j & 1]
        sub = [(keep.index(i), keep.index(j)) for i, j in edges if i in keep and j in keep]
        return numbers(len(keep), sub, keep.index(root))

    for root in range(n):
        used = {root}
        arms = []
        for u in sorted(adj[root]):
            if u in used:
                continue
            group = [u]
            used.add(u)
            for i in group:
                for j in adj[i]-used:
                    group.append(j)
                    used.add(j)
            contacts = adj[root].intersection(group)
            # On a two-vertex arm the two contacts together form B(e,e).
            if len(group) > 1 and (len(contacts) == 1 or len(group) == 2
                                   or any(len(adj[v]) >= 3 for v in contacts)):
                arm = sum(1 << i for i in group)
                arms.append((arm, data(arm, u)[0]))
        if not arms:
            continue
        full = (1 << n)-1
        ag, _, dg = data(full, root)
        for mask in range(1, 1 << len(arms)):
            take = [z for j, z in enumerate(arms) if mask >> j & 1]
            added = sum(t for t, _ in take)
            size = added.bit_count()
            ax, _, dx = data(full ^ added, root)
            delta = sum(a for _, a in take)+ax-ag
            assert delta in (0, 1)
            gap = (size+4)//5 - (dg-dx+delta)
            assert gap >= 0
            stats[len(take)] += 1
            if not gap:
                equality[delta, size % 5] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    counts = Counter()
    sharp = Counter()
    for n, edges in graphs(7):
        cuts(n, edges, counts, sharp)
    print("cases", counts.total(), sorted(counts.items()))
    print("tight", sharp.total(), sorted(sharp.items()))
    square = [(0, 1), (1, 2), (2, 3), (3, 4), (1, 4)]
    line = [(0, 1), (1, 2), (2, 3)]
    assert numbers(5, square, 0) == (3, 3, 1)
    assert numbers(4, line, 0) == (2, 2, 0)
