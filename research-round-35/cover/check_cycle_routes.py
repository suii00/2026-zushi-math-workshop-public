"""Check coverage by the odd-cycle rules, independently of the score arithmetic."""

from itertools import product
from pathlib import Path
import re
import sys

if __name__ == "__main__" and sys.argv[1:] not in ([], ["--all"]):
    raise SystemExit("Usage: check_cycle_routes.py [--all]")
ALL_Q = sys.argv[1:] == ["--all"]

# The new checker verifies that every Bbare is Regular.
BLACK = ("br", "or", "os") if ALL_Q else ("br", "bs", "or", "os")
# bn and bm distinguish the two Wbare classes, bn being W0.
# oh is W1. Each W1 table is checked to be Far by the score program.
WHITE = ("bn", "bm", "on", "of", "oh") if ALL_Q else ("bn", "on", "of")


def vertex(a):
    if a in BLACK:
        labels = {"cb", "Bbare" if a[0] == "b" else "Bother",
                  "Regular" if a[1] == "r" else "Special"}
        if ALL_Q and a == "br":
            labels.add("B0")
        if a == "or":
            labels.add("NonBareReg")
    else:
        assert a in WHITE
        labels = {"cw", "Wbare" if a[0] == "b" else "Wother",
                  "Near" if a[1] in "nm" else "Far"}
        if ALL_Q and a != "bn":
            labels.add("WnotPlain")
        if ALL_Q and a in ("bm", "on"):
            labels.add("NearOther")
        if ALL_Q and a == "of":
            labels.add("FarCold")
    return frozenset(labels)


def rules():
    # Only the two elementary binary operations on alternating paths.
    # Tip and special cuts are treated separately.
    name = "check_all.cpp" if ALL_Q else "check_odd_cycle_gap.cpp"
    source = Path(__file__).with_name(name).read_text()
    result = {"join": [], "connect": []}
    for line in source.splitlines():
        if line.strip().startswith(("join(", "connect(")):
            match = re.fullmatch(r"\s*(join|connect)\(([^;]+)\);", line)
            assert match, line
            args = match[2].replace("prev[", "").replace("]", "").split(",")
            assert len(args) == 3 and all(a.isalpha() for a in args)
            result[match[1]].append(tuple(args))
    assert len(result["join"]) == (44 if ALL_Q else 32)
    assert len(result["connect"]) == (14 if ALL_Q else 12)
    if ALL_Q:
        # A separate rule deals with two arms of the specified pattern.
        assert "changed|=two_arms(g,enter);" in source
    return result["join"], result["connect"]


JOIN, CONNECT = rules()


def extend(a, suffix):
    if not suffix:
        return vertex(a)
    labels = {t for x, y, t in JOIN if x in vertex(a) and y in suffix}
    if ALL_Q:
        # Read B0 (W0|W1) (B0 W0)* from the remote end. Arms that
        # end in black are checked against the generated ColdB type.
        if "NormalW" in labels:
            match = (a in ("bn", "oh") and "B0" in suffix
                     or a == "bn" and "PatternB" in suffix)
            if match:
                labels.add("PatternW")
        if "NormalB" in labels:
            match = a == "br" and "PatternW" in suffix
            if match:
                labels.add("PatternB")
            assert match == ("ColdB" not in labels)
            assert ("ColdSafeB" in labels) == ("SafeB" in labels and not match)
    return frozenset(labels)


def ok(left, right, root):
    return any(x in left and y in right and t == root for x, y, t in CONNECT)


def interior():
    # Grow each arm from the distant endpoint inward, omitting the entry.
    # Record reachable types on the full arm, the arm minus its endpoint,
    # and the arm starting with Tip if the distant endpoint is Special.
    states = set()
    for a in BLACK:
        labels = vertex(a)
        turned = frozenset({"Tip"}) if "Special" in labels else frozenset()
        states.add((labels, frozenset(), turned, True, int(a[0] == "b")))
    todo = list(states)
    while todo:
        full, free, turned, black, short = todo.pop()
        for a in WHITE if black else BLACK:
            # For the exceptional arms track Bbare, Near Bbare,
            # Bbare Near Bbare and Wbare Bbare Near Bbare as lengths 1..4.
            step = 0
            if short == 1 and "Near" in vertex(a):
                step = 2
            if short == 2 and "Bbare" in vertex(a):
                step = 3
            if short == 3 and "Wbare" in vertex(a):
                step = 4
            free2 = extend(a, free)
            if not free:
                free2 |= {"FreeW"}
            new = (extend(a, full), free2,
                   extend(a, turned) if turned else turned, not black, step)
            assert new[0] and new[1] and (not turned or new[2])
            if new not in states:
                states.add(new)
                todo.append(new)

    def test(a, left, right):
        normal, free, turn, black, _ = left
        other, free2, turn2, _, _ = right
        if black:
            x = extend(a, free)
            if not free:
                x |= {"FreeW"}
            return ((ALL_Q and (normal & {"B0", "PatternB"})
                     and (other & {"B0", "PatternB"}))
                    or ok(extend(a, normal), other, "White")
                    or ok(x, turn2, "White"))
        return (ok(extend(a, normal), other, "Black")
                or (turn and ok(extend(a, turn), free2, "Black")))

    cases = 0
    for left, right in product(states, repeat=2):
        if left[3] != right[3]:
            continue
        for a in WHITE if left[3] else BLACK:
            if not test(a, left, right) and not test(a, right, left):
                assert left[4] == right[4] == (3 if left[3] else 4)
            cases += 1
    return len(states), cases


def endpoints():
    # Read away from the entry v0, tracking requests for the unprocessed
    # suffix. Simultaneously build v2,...,v_i in the opposite orientation,
    # so as to recognize the cut v1-v2 at the distant endpoint.
    states = set()
    for a in BLACK:
        todo = frozenset(y for x, y, t in CONNECT
                         if x in vertex(a) and t == "Black")
        states.add((todo, True, 0 if "Bbare" in vertex(a) else -1, None))
    todo = list(states)
    cases = 0
    while todo:
        need, black, phase, arm = todo.pop()
        for a in WHITE if black else BLACK:
            ask = frozenset(y for x, y, t in JOIN
                            if x in vertex(a) and t in need)
            if phase == 0 and "Wbare" in vertex(a):
                next_phase, next_arm = 1, frozenset()
            else:
                next_phase = -1
                next_arm = None if arm is None else extend(a, arm)
                assert next_arm is None or next_arm
            if not black:  # stop at this black vertex
                cases += 1
                if not (need & vertex(a)):
                    triangle = phase == 1 and "Bother" in vertex(a)
                    shifted = next_arm and "EndB" in next_arm
                    assert triangle or shifted
            new = (ask, not black, next_phase, next_arm)
            if new not in states:
                states.add(new)
                todo.append(new)
    return len(states), cases


def cuts():
    # Check the two attachment orders used by small() against the
    # undirected cycle with one edge deleted.
    cases = 0
    positions = [(7, 3), (9, 4)]
    if ALL_Q:
        positions += [(3, 1), (5, 3)]
    for n, mid in positions:
        for cut, first in product(range(n), (1, -1)):
            seen = {mid}
            used = set()
            for side in (first, -first):
                i = cut if side == 1 else (cut + 1) % n
                while i != mid:
                    assert i not in seen
                    seen.add(i)
                    j = (i - side) % n
                    edge = j if side == 1 else i
                    assert {i, j} == {edge, (edge + 1) % n}
                    used.add(edge)
                    i = j
            assert seen == set(range(n))
            assert used == set(range(n)) - {cut}
            cases += 1
    return cases


def across():
    # Check the two readings of the same arms against a labelled cycle.
    # Sample each arm up to length 19; the text proves the recurrence.
    cases = 0
    for x in "wh":
        left, back = "b" + x + "bwb", "wb"
        for _ in range(8):
            tip = back + x + "b"
            options = [("b", tip + "b")]
            for y in "wh":
                right, shifted = "b" + y + "b", tip + "b" + y + "b"
                for _ in range(9):
                    options.append((right, shifted))
                    right += "wb"
                    shifted += "wb"
            for right, shifted in options:
                labels = left + "c" + right[::-1]
                n = len(labels)
                mid = len(left)
                # Keep the first black vertex of the left arm separate.
                single = mid - 1
                path = (list(range(mid - 2, -1, -1))
                        + list(range(n - 1, mid, -1)))
                assert sorted(path + [single, mid]) == list(range(n))
                assert labels[single] == "b"
                assert "".join(labels[i] for i in path) == shifted
                assert all((i - j) % n == 1 for i, j in zip(path, path[1:]))
                assert path[-1] == mid + 1 and path[0] == single - 1
                cases += 1
            left += "wb"
            back += "wb"
    return cases


if __name__ == "__main__":
    print("interior", *interior())
    print("endpoints", *endpoints())
    print("cuts", cuts())
    if ALL_Q:
        print("across samples", across())
