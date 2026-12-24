"""Problem 13: Fool's Solitaire on trees mixing depth-1, depth-2, and depth-3 arms with a handle path.

Tree structure T(m1, m2, m3; L):
- Root r = 0 (starts empty; must end occupied).
- m1 depth-1 arms: single leaf v adjacent to 0. (Each is an isolated leaf, never used in moves? Wait: can a depth-1 leaf be moved to 0? No, moving leaf u over 0 requires 0 occupied!)
- m2 depth-2 arms: (0, u_i, w_i) where u_i is stem adjacent to 0 and w_i has p2_i >= 1 leaves.
  Wait: a depth-2 arm (0 -- u -- w -- {leaves}) IS a depth-3 arm if it has leaves, or depth-2 if w IS the leaf!
  Let's be exact about depth:
  - Depth 1 arm: leaf l attached to 0 (edge 0-l).
  - Depth 2 arm: stem u -- leaf/support w, with p2 >= 0 leaves? Wait: if w has 0 leaves, (0-u-w) is depth 2 (2 edges from 0); if w has p>=1 leaves, it's depth 3 (Round 9's arm)!
- Handle path of length L >= 3 edges: 0 - h1 - h2 - ... - hL.

Let's analyze BOTH:
1. Small exact BFS for small (m1, m2, m3, L) to discover optimal root-occupying endgames.
2. Constructive strategy for mixing depth-1, depth-2 (0-u-w), and depth-3 (0-u-w-{leaves}) arms + handle path L >= 3!
"""
from collections import deque


def build_mixed_tree(m1, m2, m3, L, leaf3=1):
    """Build edges and vertex roles for root 0, m1 depth-1 leaves, m2 depth-2 paths (0-u-w),
    m3 depth-3 brooms (0-u-w-leaves), and handle path (0-h1-...-hL).
    """
    edges = []
    nxt = 1
    d1 = []
    for _ in range(m1):
        edges.append((0, nxt))
        d1.append(nxt)
        nxt += 1
    d2 = []
    for _ in range(m2):
        u, w = nxt, nxt + 1
        edges.extend([(0, u), (u, w)])
        d2.append((u, w))
        nxt += 2
    d3 = []
    for j in range(m3):
        u, w = nxt, nxt + 1
        edges.extend([(0, u), (u, w)])
        p = leaf3[j] if isinstance(leaf3, (list, tuple)) else leaf3
        leaves = []
        for _ in range(p):
            edges.append((w, nxt + 2))
            leaves.append(nxt + 2)
            nxt += 1
        nxt += 2
        d3.append((u, w, leaves))
    handle = [0]
    for _ in range(L):
        edges.append((handle[-1], nxt))
        handle.append(nxt)
        nxt += 1
    return nxt, edges, d1, d2, d3, handle


def tree_alpha(n, edges):
    """Exact maximum independent set size of a tree via greedy leaf/DP."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    order = []
    parent = [-1] * n
    stack = [0]
    while stack:
        u = stack.pop()
        order.append(u)
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                stack.append(v)
    dp0 = [0] * n
    dp1 = [1] * n
    for u in reversed(order):
        for v in adj[u]:
            if v == parent[u]:
                continue
            dp0[u] += max(dp0[v], dp1[v])
            dp1[u] += dp0[v]
    return max(dp0[0], dp1[0])


def bfs_max_root_occupied(n, edges):
    """Exact BFS from all-except-0 occupied to find max pegs in a terminal state with 0 occupied."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    triples = []
    for v in range(n):
        for u in adj[v]:
            for w in adj[v]:
                if u != w:
                    triples.append((u, v, w))
    init = ((1 << n) - 1) ^ 1
    seen = {init}
    q = deque([init])
    best_root = -1
    best_any = -1
    while q:
        st = q.popleft()
        has_move = False
        for u, v, w in triples:
            if ((st >> u) & 1) and ((st >> v) & 1) and not ((st >> w) & 1):
                has_move = True
                nst = st ^ (1 << u) ^ (1 << v) ^ (1 << w)
                if nst not in seen:
                    seen.add(nst)
                    q.append(nst)
        if not has_move:
            cnt = bin(st).count("1")
            best_any = max(best_any, cnt)
            if st & 1:
                best_root = max(best_root, cnt)
    return best_root, best_any


def mixed_strategy(d1, d2, d3, handle):
    """Constructive Fool's Solitaire move list starting with hole at 0 and ending with 0 occupied.
    Uses:
    - All depth-1 leaves stay put (never touched, they are adjacent to 0 which ends occupied? Wait:
      if 0 ends occupied AND a depth-1 leaf l ends occupied, then edge (0, l) would STILL allow a jump
      ONLY if there is an empty neighbor of 0 or l! If l is a leaf, l's only neighbor is 0!
      If 0 is ALSO adjacent to an empty vertex, say h1 or stem u, then (l, 0, h1) IS a legal move!
      WAIT A SECOND! That's a CRITICAL insight!
      In a terminal state where 0 is OCCUPIED, NO neighbor of 0 can be occupied!!
      Because every neighbor v of 0 would make (v, 0) an adjacent occupied pair, and as long as ANY neighbor of 0 or v is empty, it's NOT terminal!
      Even in a 2-vertex graph 0-v, both occupied is NOT terminal unless no third vertex exists!
      So depth-1 leaves CANNOT stay occupied if 0 ends occupied!! Wait: let's check!)
    """
    # Let's carefully verify what happens to depth-1 leaves!
    # Suppose 0 has depth-1 leaf l, and some empty neighbor e. Then if both 0 and l are occupied, (l, 0, e) is legal!
    # What if 0 ends EMPTY and l ends OCCUPIED? Then l's only neighbor is 0 (empty), so l is stuck!
    # Wait: or what if we jump l OVER 0? To jump (l, 0, x), 0 must be occupied and x empty, leaving 0 empty and l empty!
    # Let's test small cases with BFS FIRST before assuming anything!
    return []


def main():
    print("=== Exact BFS on small mixed-depth trees (hole starts at 0) ===")
    for m1, m2, m3, L in [
        (0, 1, 1, 3), (0, 2, 0, 3), (0, 2, 1, 3), (0, 1, 2, 3), (0, 2, 2, 3),
        (1, 0, 1, 3), (1, 1, 1, 3), (2, 0, 1, 3), (1, 0, 2, 3), (2, 0, 2, 3),
        (1, 1, 0, 3), (2, 1, 0, 3), (0, 1, 1, 4), (1, 0, 1, 4), (1, 1, 1, 4),
        (0, 2, 1, 4), (0, 3, 0, 3), (0, 3, 1, 3),
    ]:
        n, edges, *_ = build_mixed_tree(m1, m2, m3, L, leaf3=1)
        alpha = tree_alpha(n, edges)
        br, ba = bfs_max_root_occupied(n, edges)
        goal = (alpha + 1) // 2
        print(f"T(m1={m1},m2={m2},m3={m3},L={L}): n={n:2d}, alpha={alpha:2d}, ceil(a/2)={goal}, max_root_occ={br:2d}, max_any={ba:2d}")


if __name__ == "__main__":
    main()
