"""Check the alternating forest independently on small incidence graphs."""

from itertools import permutations


def examine(rows, m, ones, small):
    # Component labels are 0,...,m-1. Entries of rows are sets of labels.
    n = len(rows)
    choices = [p for p in permutations(range(m), n)
               if ones <= set(p) and all(q in r for q, r in zip(p, rows, strict=True))]
    if not choices:
        return (0, 0, 0, 0)
    p = min(choices, key=lambda a: len(small - set(a)))
    roots = small - set(p)
    owner = {x: x for x in roots}
    pred = {}
    todo = sorted(roots)
    for q in todo:
        for i, row in enumerate(rows):
            if q not in row or i in pred:
                continue
            pred[i] = q
            w = p[i]
            assert w in ones | small and w not in owner
            owner[w] = owner[q]
            todo.append(w)
    for i in set(range(n)) - pred.keys():
        assert not rows[i] & owner.keys()

    tried = moved = delayed = 0
    for root in roots:
        # Negative labels -1-i for the left side.
        tree = {q: set() for q in owner if owner[q] == root}
        for i, q in pred.items():
            if owner[q] == root:
                v = -1-i
                tree[v] = {p[i], q}
                tree[q].add(v)
                tree[p[i]].add(v)

        def parent_map(x):
            parent = {x: None}
            order = [x]
            for a in order:
                for b in tree[a]:
                    if b not in parent:
                        parent[b] = a
                        order.append(b)
            assert len(parent) == len(tree)
            return parent

        prior = parent_map(root)
        for x in tree:
            tried += 1
            parent = parent_map(x)
            q = x
            while q not in small:
                q = prior[q]
            moved += q != root
            delayed += x in ones
            back = parent_map(q)
            children = {v: w for w, v in back.items() if w >= 0 and v is not None}
            new = tuple(children.get(-1-i, w) for i, w in enumerate(p))
            assert new in choices and len(small - set(new)) == len(roots)
            assert len(set(new) & owner.keys() & small) == len(pred) - len(ones & owner.keys())
            for i, w in enumerate(new):
                if w in small and w in tree:
                    assert parent[w] == -1-i
    return (1, tried, moved, delayed)


def main():
    assert __debug__
    for n, m in ((1, 2), (2, 3), (2, 4), (3, 4)):
        tally = [0] * 4
        for mask in range(1 << (n*m)):
            rows = [{j for j in range(m) if mask >> (i*m+j) & 1} for i in range(n)]
            if not all(rows):
                continue
            for a in range(n+1):
                for b in range(a, m+1):
                    counts = examine(rows, m, set(range(a)), set(range(a, b)))
                    for i, v in enumerate(counts):
                        tally[i] += v
        print(n, m, *tally)


if __name__ == "__main__":
    main()
