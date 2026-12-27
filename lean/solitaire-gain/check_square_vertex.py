"""Add a vertex arbitrarily, or remove one. See SquareVertex.md."""
from collections import Counter
from itertools import product
from sys import argv
from check_twin_series import BASE
from check_eight_rank import forward, canonical_board, parse


def representatives(path,n):
    # Read one representative per class from the two searches.
    found = {}
    with open(path, encoding="utf-8") as source:
        for line in source:
            if not line.startswith("hit "):
                continue
            _,size,*edges = line.split()
            assert int(size) == n
            g = parse(edges)
            if n == 15:  # normalize 7-8 to 8-9 for canonical_board
                p = [*range(n)]
                p[7:10] = [8,9,7]
                renamed = {tuple(sorted((p[a],p[b]))) for a,b in g}
            else:
                renamed = g
            found[canonical_board(n,renamed)] = g
    assert len(found) == (9 if n == 15 else 1254)
    return list(found.values())


def base6():
    bottom = BASE | {(0,12),(2,13),(5,14)}
    return [bottom | ({(3,13)} if i else set()) | ({(4,14)} if j else set())
            for i,j in product(range(2),repeat=2)]


def check_removal(graphs):
    masks = []
    counts = Counter()
    degree = Counter()
    misses = Counter()
    for g in graphs:
        successes = []
        for v in range(17):
            if v in (8,9):
                continue
            h = {e for e in g if v not in e and e != (8,9)}
            seen = {8}
            for _ in range(16):
                for e in h:
                    if seen.intersection(e):
                        seen.update(e)
            if len(seen) < 16:
                continue
            a,b = ({u+w-j for u,w in h if j in (u,w)} for j in (8,9))
            if not any((i in a and j in b) or (i in b and j in a) for i,j in h):
                continue
            # Delete v by moving point 16 to the vacant label.
            p = list(range(16))+[v]
            h = {(p[i],p[j]) for i,j in h}
            if forward(16,h | {(8,9)}) == 7 and forward(16,h) == 9:
                successes.append(v)
                degree[sum(v in edge for edge in g)] += 1
        masks.append(sum(1 << v for v in successes))
        counts[len(successes)] += 1
        if not successes:
            misses[len(g)-16] += 1
    assert counts == {0:909,1:219,2:126}
    assert degree == {2:198,3:207,4:66}
    print("deletions",sorted(counts.items()),sorted(degree.items()))
    assert misses == dict(enumerate([4,42,174,308,242,103,29,6,1],4))
    print("irreducible",sorted(misses.items()))
    return masks


def check_counter():
    g = base6()[0] | {(2,15)}
    e = g | {(8,16),(13,16)}
    for size,edges in [(16,g),(17,e)]:
        values = forward(size,edges),forward(size,edges-{(6,7)})
        print("counterexample",size,values)
        assert values == (8,10)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    small = base6()
    middle = representatives(argv[1],15)
    large = representatives(argv[2],17)
    check_counter()
    masks = check_removal(large)
    with open(argv[3],"w",encoding="utf-8") as out:
        for group in [small,middle,large]:
            for i,g in enumerate(group):
                print(len(g),*(x for e in sorted(g) for x in e),file=out)
                if group is large:
                    print(masks[i],file=out)
