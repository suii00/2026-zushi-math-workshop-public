"""Price.md の達成列。穴の手を逐次実行し、接点の収支と独立性を確認する。"""

LEFT = "01234567abcde"
RIGHT = "PQRSVWYZABCDE"
BASE = "->04 0>- 4>57 5>40 0>13 4>56 1>04 0>12"
OTHER = BASE.translate(str.maketrans(LEFT, RIGHT))
NO_LEAF = {
    2: "->04 0>- 4>56 5>40 0>13 4>57 ->04",
    4: "->04 0>12 4>56 1>0 0>13 5>40 4>57",
    6: "->04 0>12 4>57 1>0 0>13 ->04",
}
SHORT = {
    1: "->0P 0>12 1>3b P>QR ->0P 0>45 5>6d 4>57 ->04 P>VW W>YD V>WZ Q>PV P>QS",
    2: "->01 1>2a 2>13 0>45 5>6d 4>57 ->04 ->PV P>QR V>WY W>VC V>WZ Q>PV P>QS",
    4: "->0P 0>12 1>04 0>13 4>56 5>4c 4>57 P>QR ->0P P>VW W>YD V>WZ Q>PV P>QS",
    5: "->0P 0>12 1>04 0>13 4>56 5>7e ->04 0>- P>QR ->0P P>VW W>YD V>WZ Q>PV P>QS",
    6: "->0P 0>12 P>QR ->0P 0>45 5>6d 6>57 P>VW W>YD V>WZ Q>PV P>QS 1>0P 0>13",
}


def check(sequence, leaves=False, short=None, relaxed=False):
    ports = set("0P")
    board, edges = set(), set()
    for line in (LEFT, RIGHT):
        board.update(line if leaves else line[:8])
        pairs = [(0, 1), (0, 4), (1, 2), (1, 3), (4, 5), (5, 6), (5, 7)]
        if leaves:
            pairs += list(zip((2, 3, 4, 6, 7), range(8, 13)))
        edges.update(frozenset((line[a], line[b])) for a, b in pairs)
    edges.add(frozenset(ports))

    holes = set()
    cost = 0
    erased = set()
    for move in sequence.split():
        src, dst = [w.replace("-", "") for w in move.split(">")]
        assert set(src) <= holes and set(dst) <= board - holes
        assert len(set(src + dst)) == len(src + dst)
        if not dst:
            assert len(src) == 1 and src in ports
            erased.add(src)
        elif len(dst) == 1:
            assert len(src) == 1 and dst in ports
            assert src in ports or frozenset((src, dst)) in edges
        else:
            assert len(dst) == 2 and frozenset(dst) in edges
            if src:
                assert len(src) == 1 and frozenset((src, dst[0])) in edges
            else:
                assert dst[0] in ports
        holes.difference_update(src)
        holes.update(dst)
        cost += int(bool(dst))

    for e in edges:
        assert e & holes or (relaxed and e == ports)
    if relaxed:
        assert ports == erased and not ports & holes
    # 省いた葉の付け根には駒がない。不足した一点だけは全ての葉を検査済み。
    internal = set(LEFT[1:8] + RIGHT[1:8])
    if short is not None:
        internal.remove(LEFT[short])
    assert internal <= holes
    return cost


if __name__ == "__main__":
    both = BASE + " " + OTHER
    assert check(both, relaxed=True) == 14
    assert check(both + " ->0P") == 15
    print("base", 14, 15)
    for i, steps in NO_LEAF.items():
        price = check(steps + " " + OTHER, short=i)
        assert price <= 14
        print("zero", i, price)
    for i, steps in SHORT.items():
        price = check(steps, leaves=True, short=i)
        assert price <= 14
        print("short", i, price)
