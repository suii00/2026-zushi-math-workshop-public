"""Problem 14: For the 3 failed placements (4,2,+1), (4,4,-1), (3,3,+1) from Round 9,
find the minimum Kendall-tau inversions on one patch's local order needed for a good edge-labeling."""
from collections import deque
from itertools import combinations, permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-9/geometry"))
from reorient14 import local_orders, accepts, boundary_patterns, compare  # noqa: E402
sys.path.insert(0, str(ROOT / "research-round-7/geometry"))
from orders14 import edge, good  # noqa: E402
from patch14 import girth  # noqa: E402


def verify_good_dfs(adj, n_edges):
    """Independent DFS all-pairs simple increasing-path uniqueness checker."""
    # For every start vertex s, do DFS tracking visited vertices and last edge rank.
    # If any vertex t is reached twice (via distinct simple paths), return False.
    n = len(adj)
    for s in range(n):
        seen = {s}
        stack = [(s, -1, 1 << s)]
        # Wait: standard DFS over increasing edge ranks? Let's enumerate all simple increasing paths from s!
        def dfs(u, last_r, mask):
            for v, r in adj[u]:
                if r > last_r and not ((mask >> v) & 1):
                    if v in seen:
                        return False
                    seen.add(v)
                    if not dfs(v, r, mask | (1 << v)):
                        return False
            return True
        if not dfs(s, -1, 1 << s):
            return False
    return True


def build_glued(left, right, n, m, a, b, orientation):
    l = [(a + j) % 5 for j in range(3)]
    r = [(b + orientation * j) % 5 for j in range(3)]
    mapping = dict(zip(r, l))
    fresh = n
    for v in range(m):
        if v not in mapping:
            mapping[v] = fresh
            fresh += 1
    right_mapped = [edge(mapping[i], mapping[j]) for i, j in right]
    shared = {edge(l[j], l[j + 1]) for j in (0, 1)}
    anchors = [e for e in left if e in shared]
    rshared = [e for e in right_mapped if e in shared]
    flipped = False
    if rshared != anchors:
        right_mapped = right_mapped[::-1]
        flipped = True
    return left, right_mapped, fresh, l, shared, anchors, flipped


def min_inversions_for_case(left, right, n, m, a, b, h):
    """Search by increasing Kendall-tau distance k=1,2,... on the shared/near-seam edges of one patch,
    or full patch adjacent swaps!"""
    L, R, fresh, l, shared, anchors, flipped = build_glued(left, right, n, m, a, b, h)
    # Check both reversing/swapping adjacent pairs in L or R:
    # Note: reversing ONE patch's order is a valid local good order too! Wait: in reorient14.py,
    # if rshared != anchors, R was reversed so shared edges match anchors order.
    # For k=1,2,... adjacent transpositions in R (not swapping the two anchors relative to each other,
    # OR allowing any adjacent swap in R that preserves good(R)!):
    # First: precompute all pairs of edges in R whose swap preserves good(R) (or just test good(R_swapped))!
    # Wait: R has 41 edges (or L has 37 edges). Let's check sizes!
    print(f"Case ({a},{b},{h:+d}): |L|={len(L)}, |R|={len(R)}, fresh={fresh}, anchors={anchors}")

    def make_adj(seq):
        adj = [[] for _ in range(fresh)]
        for i, (u, v) in enumerate(seq):
            adj[u].append((v, i))
            adj[v].append((u, i))
        return adj

    def check_good_patch(seq):
        return accepts(seq, fresh)

    # First check k=0 just to confirm impossible
    # Try k=1 single swaps (non-adjacent swaps too? Start with adjacent swaps, then arbitrary 1-swap!)
    def test_merged(L_seq, R_seq):
        # First check anchors order matches
        if [e for e in R_seq if e in shared] != [e for e in L_seq if e in shared]:
            return None
        strips = []
        for ls in (L_seq, R_seq):
            row = [[]]
            for e in ls:
                if e in shared:
                    row.append([])
                else:
                    row[-1].append(e)
            strips.append(row)
        # Try fast block merges first, then boundary_patterns if needed
        for bits in ((0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)):
            seq = []
            for k_idx, bit in enumerate(bits):
                seq += strips[bit][k_idx] + strips[1 - bit][k_idx]
                if k_idx < 2:
                    seq.append(anchors[k_idx])
            if accepts(seq, fresh):
                return seq
        # Fallback: check boundary_patterns on the 3 strips
        layers = [list(boundary_patterns(strips[0][k_idx], strips[1][k_idx], set(l))) for k_idx in range(3)]
        if len(layers[0]) * len(layers[1]) * len(layers[2]) <= 5000:
            from itertools import product
            for x, y, z in product(*layers):
                seq = x + anchors[:1] + y + anchors[1:] + z
                if accepts(seq, fresh):
                    return seq
        return None

    # Test k=1 adjacent swaps on L and on R
    for side_name, seq, is_R in [("L", L, False), ("R", R, True)]:
        for i in range(len(seq) - 1):
            cand = seq[:]
            cand[i], cand[i + 1] = cand[i + 1], cand[i]
            if not check_good_patch(cand):
                continue
            wit = test_merged(cand, R) if not is_R else test_merged(L, cand)
            if wit is not None:
                adj = make_adj(wit)
                assert good(adj, list(range(len(wit))))
                assert verify_good_dfs(adj, len(wit))
                print(f"  FOUND at k=1 adjacent swap on {side_name} at pos {i}: swapped {seq[i]} <-> {seq[i+1]}")
                return 1, side_name, [(i, seq[i], seq[i+1])], wit

    # Test k=1 arbitrary swap (distance > 1) on L or R
    for side_name, seq, is_R in [("L", L, False), ("R", R, True)]:
        for i in range(len(seq)):
            for j in range(i + 2, len(seq)):
                cand = seq[:]
                cand[i], cand[j] = cand[j], cand[i]
                if not check_good_patch(cand):
                    continue
                wit = test_merged(cand, R) if not is_R else test_merged(L, cand)
                if wit is not None:
                    adj = make_adj(wit)
                    assert good(adj, list(range(len(wit))))
                    assert verify_good_dfs(adj, len(wit))
                    print(f"  FOUND at 1 transposition (span {j-i}) on {side_name}: {seq[i]} <-> {seq[j]}")
                    return 1, side_name, [(i, j)], wit

    # Test k=2 adjacent swaps (only among edges touching terminals l or within 2 steps, or all pairs of good-preserving adj swaps)
    for side_name, seq, is_R in [("L", L, False), ("R", R, True)]:
        # Find adjacent swaps that preserve patch goodness or test pairs of disjoint/near swaps
        for i in range(len(seq) - 1):
            c1 = seq[:]
            c1[i], c1[i + 1] = c1[i + 1], c1[i]
            for j in range(i + 1, len(seq) - 1):
                c2 = c1[:]
                c2[j], c2[j + 1] = c2[j + 1], c2[j]
                if not check_good_patch(c2):
                    continue
                wit = test_merged(c2, R) if not is_R else test_merged(L, c2)
                if wit is not None:
                    adj = make_adj(wit)
                    assert good(adj, list(range(len(wit))))
                    assert verify_good_dfs(adj, len(wit))
                    print(f"  FOUND at k=2 adjacent swaps on {side_name} at ({i},{j})")
                    return 2, side_name, [(i, j)], wit

    print("  Not found at k<=2 swaps")
    return None


def main():
    left, right, n, m = local_orders()
    for a, b, h in [(4, 2, 1), (4, 4, -1), (3, 3, 1)]:
        min_inversions_for_case(left, right, n, m, a, b, h)


if __name__ == "__main__":
    main()
