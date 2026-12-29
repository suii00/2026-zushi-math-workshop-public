"""問題13のサボテン等号分類。四本腕を再び子盤にできる語の必要条件。"""

from collections import deque
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_square_equality import label, lower


def pair(initial, advance, accept, budget):
    """葉根 x と隣点 v の二点。v の先に initial で指定した子盤を置く。"""
    start = (1, 1, initial, "", 0)
    queue = deque([start])
    seen = {start}
    ends = set()
    while queue:
        x, v, parts, word, cost = queue.popleft()
        if not (x and v) and all(accept(p, v) for p in parts):
            ends.add((word, x, cost))

        def insert(a, b, ps=parts, letter="", payment=0):
            z = (a, b, ps, word + letter, cost + payment)
            if cost + payment <= budget and z not in seen:
                queue.append(z)
                seen.add(z)

        if not x:
            insert(1, v, letter="C")
        else:
            insert(0, v, letter="D", payment=1)
            insert(0, 1 - v, letter="U" if v else "L", payment=1)

        def act(ps, j, c):
            z = advance(ps[j], c)
            if z is not None:
                return ps[:j] + (z,) + ps[j + 1:]
            return None

        for i in range(len(parts)):
            ps = act(parts, i, "L" if v else "U")
            if ps:
                insert(x, 1 - v, ps)
            if not v:
                continue
            # x から v を越して子に入るときだけ、ここで一手支払う。
            ps = act(parts, i, "C" if x else "D")
            if ps:
                insert(1 - x, 0, ps, payment=x)
            ps = act(parts, i, "D")
            if ps:
                for j in range(len(parts)):
                    if j != i:
                        qs = act(ps, j, "C")
                        if qs:
                            insert(x, 0, qs)
    return ends, len(seen)


def arm():
    def advance(p, c):
        z = label(p, c)
        return z if z != "!" else None

    def accept(p, v):
        return p and (p != "D" or not v)

    # この二条件では両子盤とも最少である。
    ends, size = pair(("", ""), advance, accept, 2)
    low = {(w, x) for w, x, k in ends if k <= 1}
    two = {(w, x) for w, x, k in ends if k == 2 and w.count("D") + w.count("L") >= 2}
    assert all(k >= 1 for _, _, k in ends)
    assert low == {("U", 1), ("U", 0), ("UC", 1)}
    assert two == {("DD", 1), ("DL", 1)}
    print("arm", size, sorted(low), sorted(two))


def four(extra):
    def advance(p, c):
        k, w = p
        if not k:
            return (0, w + c) if w + c in {"U", "UC"} else None
        if not w and c not in "DU":
            return None
        if sum(a != "C" for a in w + c) > k + 1:
            return None
        return k, w + c

    def accept(p, v):
        k, w = p
        return w and not (v and k == 1 and w.count("D") + w.count("L") >= 2)

    initial = tuple((k, "") for k in extra)
    ends, size = pair(initial, advance, accept, 3 - sum(extra))
    for w, x, k in ends:
        assert k + sum(extra) == 3
        state = ""
        for c in w:
            state = label(state, c)
        assert state in {"D", "DU", "U", "*"} and (state != "D" or x)
    print("four", extra, size, len(ends))


def run():
    for square, twin in [(False, False), (True, False), (False, True)]:
        print("binary", square, twin, lower(square, twin, True), lower(square, twin, False))
    arm()
    for extra in [(0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (2, 0, 0, 0)]:
        four(extra)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions disabled")
    run()
