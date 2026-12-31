"""六点と二十点の追加。旧根で使う語を指定し、全操作を再生する。"""

from check_arms import edges, independent, jump
from check_branches import arms
from check_interiors import check as check_inside


# 各行の初手は新根での U。以降の英字は旧手順を接続する印。
CASES = {
    ("D", 0): [
        "U10 D 320 652 201",
        "U20 D 432 520 102",
        "U32 102 D 523 432",
        "U43 023 D 652 234",
    ],
    ("D", 1): [
        "U10 D 201 432 520 102",
        "U23 102 D 201 652",
        "U32 102 D 201 652",
        "U43 023 D 102 234 652",
    ],
    ("U", 0): [
        "U10 320 U1 652",
        "U23 102 520 U1",
        "U32 U2 520 102",
        "U43 523 U2 234",
    ],
    ("U", 1): [
        "U10 320 U2 201 652",
        "U23 102 520 U2 201",
        "U32 102 520 U2 201",
        "U43 523 U2 234 102",
    ],
    ("UL", 0): [
        "U10 320 U2 L2 652",
        "U23 U2 L2 652",
        "U32 U2 L2 652",
        "U43 523 U2 L1 234",
    ],
    ("UL", 1): [
        "U10 320 U2 L2 652 201",
        "U23 U2 L1 201 652",
        "U32 U2 L1 201 652",
        "U43 523 U2 L2 102 234",
    ],
    ("UCU", 0): [
        "U10 320 U2 C25 U2",
        "U23 U2 C25 U2",
        "U32 U2 C25 U2",
        "U43 523 U2 C23 U2",
    ],
}

# 二十点で旧根の U の後に旧根が埋まる場合の、二つの新しい葉。
LEAVES = {
    8: [("U", 8, 7), (0, 2, 7), (4, 3, 2), (5, 2, 0), ("U", 2), (0, 2, 3),
        (10, 9, 2), (2, 3, 4), (12, 11, 10), (14, 13, 2), (2, 7, 8), (16, 15, 14),
        (18, 17, 2), (20, 19, 18)],
    12: [("D", 12), (10, 11, 12), (2, 9, 10), ("U", 2), (1, 0, 30), (3, 2, 0),
         (6, 5, 2), (7, 2, 5), (14, 13, 2), (2, 5, 6), (16, 15, 14), (18, 17, 2),
         (20, 19, 18), (30, 0, 1)],
}


def shape(large=False):
    graph = edges([1, 0, 2, 3, 4], [2, 5, 6])
    if large:
        graph |= edges([2, 7, 8], [2, 9, 10, 11, 12], [2, 13, 14, 15, 16],
                       [2, 17, 18, 19, 20])
    return graph


def inactive():
    for occupied, row in enumerate(("320 102 523 432", "107 320 701 652")):
        graph = shape() | edges([0, 7])
        state = set(range(1 - occupied, 7))
        touched = False
        for step in row.split():
            state = jump(graph, state, *map(int, step))
            touched |= 2 not in state
        assert touched and len(row.split()) == 4
        assert state <= {1, 2, 4, 6} and independent(graph, state)


# 0 が旧根。番号 30 以上は旧点。各語を実現する旧盤とその費用。
OLD = {
    ("D", 0): (edges([0, 30]), 1),
    ("D", 1): (edges([0, 30, 31]), 2),
    ("U", 0): (edges([0, 30]), 1),
    ("U", 1): (edges([0, 30], [0, 31, 32]), 2),
    ("UL", 0): (edges([0, 30], [0, 31, 32]), 3),
    ("UL", 1): (edges([0, 30, 33], [0, 31, 32]), 4),
    ("UCU", 0): (edges([0, 30], [0, 31]), 2),
}


def replay(root, word, occupied, row, large=False):
    old, price = OLD[word, occupied]
    graph = old | shape(large)
    state = set().union(*graph)
    first, *rest = row
    assert first[1] == root
    if first[0] == "U":
        assert len(first) == 3 and frozenset(first[1:]) in shape(large)
    else:
        assert large and first == ("D", 12)
    state -= set(first[1:])
    touched = 2 not in state
    cost = 1
    used = ""
    for step in rest:
        op = step[0]
        if isinstance(op, int):
            assert not used or used == word
            if max(step) >= 30:
                assert used == word and occupied and max(step) == 30
            state = jump(graph, state, *step)
            cost += 1
        else:
            if op == "D":
                assert step == ("D",) and 0 not in state
            elif op == "U":
                assert step[1] in (1, 2)
                state = jump(graph, state, 31 if used else 30, 0, step[1])
            elif op == "L":
                assert step[1] in (1, 2)
                state = jump(graph, state, step[1], 0, 30)
            else:
                assert op == "C" and step[1:] in ((2, 3), (2, 5))
                state = jump(graph, state, step[2], step[1], 0)
            cost += int(op != "D")
            used += op
            assert word.startswith(used)
            if used == "U" and (word == "UL" or (word == "U" and occupied)):
                state = jump(graph, state, 32, 31, 0)
                cost += 1
            elif used == "D" and occupied:
                state = jump(graph, state, 31, 30, 0)
                cost += 1
            elif used == "UL" and occupied:
                state = jump(graph, state, 33, 30, 0)
                cost += 1
            if used == word:
                assert (0 in state) == bool(occupied)
        touched |= 2 not in state
    assert used == word and touched
    assert state & set().union(*old) == ({30} if not occupied and word in ("D", "UL") else set())
    assert independent(graph, state)
    assert not state & ({0, 3, 5} | (set(range(7, 20, 2)) if large else set()))
    return cost - price


def main():
    inactive()
    assert CASES.keys() == OLD.keys()
    assert set(OLD) == {(w, q) for w in ("D", "U", "UL", "UCU") for q in (0, 1)
                        if (w, q) != ("UCU", 1)}
    for (word, occupied), rows in CASES.items():
        assert len(rows) == 4
        costs = []
        for root, row in enumerate(rows, 1):
            path = [tuple(int(x) if x.isdigit() else x for x in s) for s in row.split()]
            costs.append(replay(root, word, occupied, path))
        assert max(costs) <= 4
        assert costs[1] <= 3 or (word, occupied) == ("U", 1)
        print(word, occupied, *costs)
    inside = check_inside(arms((2, 4, 4, 4)), False, None, 1)
    assert set(LEAVES) == {8, 12}
    leaves = [replay(x, "U", 1, row, True) for x, row in LEAVES.items()]
    assert max(leaves) <= 13
    print("inside", inside, "leaves", *leaves)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
