from collections import Counter
from functools import cache
from itertools import combinations

def points(s):
    while s:
        yield s & -s
        s &= s - 1

def boards(n):
    edges = [(1 << a, 1 << b) for a, b in combinations(range(n), 2)]
    all_points = (1 << n) - 1
    for code in range(1 << len(edges)):
        graph = {x: 0 for x in points(all_points)}
        for j, (x, y) in enumerate(edges):
            if code >> j & 1:
                graph[x] |= y
                graph[y] |= x
        reached = 1
        for _ in range(n - 1):
            for x in points(reached):
                reached |= graph[x]
        if reached == all_points:
            yield graph

class UnionViolation(ValueError):
    """A nonempty subfamily whose union has at most as many points as stars."""

    def __init__(self, indices):
        self.indices = frozenset(indices)
        super().__init__(f"Union condition fails for stars {sorted(self.indices)}")


def choose_forest(stars):
    """Freeze one star at a time. The current matching may move on frozen pairs."""
    choices = [sorted({center, *neighbors}) for center, neighbors in stars]
    at = [None] * len(stars)
    owner = {}

    def augment(start, avoid):
        queue = [start]
        via = {}
        for i in queue:
            for v in choices[i]:
                if v == avoid or v in via:
                    continue
                via[v] = i
                if v in owner:
                    queue.append(owner[v])
                    continue
                while v is not None:
                    j = via[v]
                    owner[v] = j
                    at[j], v = v, at[j]
                return
        # Every reached point is matched to one of the queued stars.
        # The initial unmatched star gives the strict Hall violation.
        assert len(via) + 1 == len(queue)
        raise UnionViolation(queue)

    result = []
    for i, (center, _) in enumerate(stars):
        if i == 0:
            for j in range(len(stars)):
                augment(j, center)
        elif center in owner:
            j = owner.pop(center)
            at[j] = None
            augment(j, center)
        y = at[i]
        assert y != center
        result.append(y)
        choices[i] = (center, y)
    return result

def verify(graph, totals):
    full = sum(graph)
    independent = [s for s in range(full + 1)
                   if all(not graph[x] & s for x in points(s))]
    alpha = max(s.bit_count() for s in independent)

    @cache
    def best(s):
        if not s:
            return 0
        x = s & -s
        return max(best(s ^ x), 1 + best((s ^ x) & ~graph[x]))

    def build(h, root):
        """Return a selection and a forest on h. The phantom parent is 0."""
        original = h
        selected, active, fixed = 0, [], []
        if best(h ^ root) == best(h):
            active = [[0, root]]
            h ^= root
        else:
            selected = root
            h ^= root
            active = [[root, y] for y in points(h & graph[root])]
            h &= ~graph[root]
        while active:
            assert best(h) == best(original) - selected.bit_count()
            pair = next(((i, j) for i, j in combinations(range(len(active)), 2)
                         if graph[active[i][-1]] & active[j][-1]), None)
            if pair:
                i, j = pair
                assert active[j][0]
                active[i].extend(active.pop(j)[:0:-1])
                totals["merge"] += 1
                continue
            extension = next(((path, x) for path in active
                              for x in points(graph[path[-1]] & h)
                              if best(h ^ x) == best(h)), None)
            if extension:
                path, x = extension
                path.append(x)
                h ^= x
                totals["extend"] += 1
                continue
            forced = 0
            for path in active:
                forced |= graph[path[-1]] & h
            fixed.extend(active)
            active = []
            assert all(best(h ^ x) < best(h) for x in points(forced))
            selected |= forced
            h &= ~forced
            for x in points(forced):
                active.extend([x, y] for y in points(graph[x] & h))
                h &= ~graph[x]
        assert best(h) == best(original) - selected.bit_count()
        ends = sum(p[-1] for p in fixed)
        assert ends in independent
        assert not any(graph[x] & h for x in points(ends | selected))
        for s in range(1, 1 << len(fixed)):
            union = set()
            for i, path in enumerate(fixed):
                if s >> i & 1:
                    union.add(path[0])
                    union.update(points(graph[path[-1]] & selected))
            assert len(union) > s.bit_count()
        targets = choose_forest([(path[0], points(graph[path[-1]] & selected))
                                 for path in fixed])
        edges = []
        for path, y in zip(fixed, targets, strict=True):
            assert y != path[0] and y & graph[path[-1]] & selected
            seq = [x for x in path if x] + [y]
            edges.extend(zip(seq, seq[1:]))
        while h:
            previous = original & ~h
            x = next(x for x in points(h) if graph[x] & previous)
            y = next(points(graph[x] & previous))
            part = x
            for _ in graph:
                for a in points(part):
                    part |= graph[a] & h
            more, tree = build(part, x)
            edges.extend(tree)
            edges.append((x, y))
            selected |= more
            h &= ~part
            totals["restart"] += 1
        return selected, edges

    for root in graph:
        totals["roots"] += 1
        selected, edges = build(full, root)
        assert selected in independent and selected.bit_count() == alpha
        assert not selected & root or all(s & root or s.bit_count() < alpha
                                          for s in independent)
        labels = {x: x for x in graph}
        degrees = Counter()
        count = 0
        for must, pairs in [(True, edges), (False, combinations(graph, 2))]:
            for a, b in pairs:
                if not graph[a] & b or labels[a] == labels[b]:
                    assert not must
                    continue
                count += 1
                degrees.update((a, b))
                labels = {x: labels[a] if i == labels[b] else i for x, i in labels.items()}
        assert count == len(graph) - 1
        for x in graph:
            assert selected & x or degrees[x] >= (1 if x == root else 2)
    return True


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts = Counter()
    for size in range(1, 7):
        for g in boards(size):
            verify(g, counts)
            counts["graphs"] += 1
    print(dict(sorted(counts.items())))
