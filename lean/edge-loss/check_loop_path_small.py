"""Direct checks for a second block reached through a cycle. See LoopPath.md."""
from collections import Counter

from check_unicyclic_small import solve_component


def verify():
    # Two triangles sharing an edge. A cycle is added at a vertex of
    # degree three or two, or one bridge farther from that vertex.
    theta = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    count = Counter()
    ranks = Counter()
    for entrance in (0, 2):
        for bridge in (0, 1):
            y = 4 if bridge else entrance
            base = theta + ([(entrance, y)] if bridge else [])
            for length in range(3, 7):
                size = 4 + bridge + length - 1
                ring = [y, *range(4 + bridge, size), y]
                body = base + list(zip(ring, ring[1:]))
                for short in range(1, length//2+1):
                    p = ring[short]
                    for leaf in [None, *ring[:-1]]:
                        edges = body + ([(leaf, size)] if leaf is not None else [])
                        n = size + (leaf is not None)
                        for stem in (0, 1):
                            if stem:
                                edges.append((p, n))
                            total = n + stem
                            assert len(edges) - total + 1 == 3
                            d = solve_component(total, edges, n if stem else p)[2]
                            assert 5*d <= total
                            count[length, short] += 1
                            ranks[d] += 1
    print("boards", count.total(), "by d", sorted(ranks.items()))
    print("by (length,distance)", sorted(count.items()))


if __name__ == "__main__":
    verify()
