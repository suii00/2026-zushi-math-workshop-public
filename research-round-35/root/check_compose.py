"""Finite checks for Compose.md. Python 3.12, no files or external programs."""
from check_bridge_leaves import cycles
from check_insertions import original


def local():
    # The two additional pairs are bt,cu. Record holes only on the old path.
    path = "tbprqcu"
    tests = [
        ("t", "pbt qrp ucq", "r", "t"),
        ("tb", "rpb cqr", "pq", "u"),
        ("b", "rpb tbp cqr", "q", "u"),
        ("bp", "qrp ucq", "r", "t"),
    ]
    for holes, moves, old, white in tests:
        pegs = set(path) - set(holes)
        for i, j, k in moves.split():
            assert i + j + k in path or k + j + i in path
            assert i in pegs and j in pegs and k not in pegs
            pegs = (pegs - {i, j}) | {k}
        assert set("prq") - pegs == set(old)
        assert pegs.intersection("tu") == {white}
        assert all(not set(pair) <= pegs for pair in ("bt", "cu"))
    return len(tests)


def boards():
    count = roots = 0
    for h, k in [(3, 3), (3, 4), (4, 3), (4, 4)]:
        links = [[(0, 1), (1, 0)], [(0, 0)], [(0, 2)]]
        n, basic = cycles([h, k], links)
        centres = list(range(h + k, n, 3))
        extra = [(b, c) for b in centres for c in centres if b < c]
        extra += [(b, c + j) for b in centres for c in centres if b != c for j in (1, 2)]
        alpha = 6 + h // 2 + k // 2
        odd = (h // 2) % 2 + (k // 2) % 2
        for edges in [basic, basic + extra]:
            original(n, edges, alpha + 3 - 1 + odd - 1)
            count += 1
            roots += n
    return count, roots


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print("local", local())
    print("boards and roots", *boards())
