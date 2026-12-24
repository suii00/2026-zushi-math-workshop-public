"""Check all eligible chords by comparing the trees rooted at the attachment."""
from itertools import combinations


def rooted(edges, root):
    adj = {}
    for a, b in edges:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    if root not in adj or len(adj) != len(edges)+1:
        return None
    seen = set()

    def code(v):
        seen.add(v)
        return tuple(sorted(code(t) for t in adj[v] if t not in seen))
    shape = code(root)
    return shape if len(seen) == len(adj) else None


def check(length):
    # The two short arms are -4,-3 and -2,-1. The centre is 0.
    tree = {(-4, -3), (-3, 0), (-2, -1), (-1, 0)}
    tree.update((i, i+1) for i in range(length-1))
    target = rooted(tree, length-1)
    assert target is not None
    occupied = {-4, -2, 0} | set(range(2, length, 2))
    matched = []
    count = 0
    for e in combinations(range(-4, length), 2):
        if e in tree or set(e) <= occupied:
            continue
        for f in tree:
            count += 1
            if rooted((tree | {e}) - {f}, length-1) == target:
                matched.append((e, f))
    assert matched == [((-4, 3), (2, 3)), ((-2, 3), (2, 3))]
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print("eligible replacements:", sum(check(length) for length in range(5, 21)))
