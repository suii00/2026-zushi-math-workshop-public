"""FourCliques.md. Check all prescribed starts and ends by forward play."""
from check_clique_reach import examine, graph, reachable


def small():
    moves = graph((3, 4), [(0, 3)])[2]
    seen = reachable(7, moves, 1)
    assert 1 << 1 not in seen and 1 << 2 not in seen
    assert 1 << 1 | 1 << 4 in seen
    moves = graph((4, 4), [(0, 4)])[2]
    assert {1, 2, 4, 8, 16, 32, 64, 128} <= reachable(8, moves, 0)
    print("singletons on 3+4 and 4+4 checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    small()
    examine("bridge", (4, 4), [(0, 4)])
    examine("unequal", (4, 5), [(0, 4)])
    for i in (4, 5):
        examine(f"chain {i}", (4, 4, 4), [(0, 4), (i, 8)])
        examine(f"mixed {i}", (4, 5, 4), [(0, 4), (i, 9)])
        for j in (8, 9):
            examine(f"long {i} {j}", (4, 4, 4, 4), [(0, 4), (i, 8), (j, 12)])
    for i, j in ((0, 0), (0, 1), (1, 2)):
        examine(f"star {i} {j}", (4, 4, 4, 4), [(0, 4), (i, 8), (j, 12)])
