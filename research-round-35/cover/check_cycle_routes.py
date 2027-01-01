"""Check coverage by the odd-cycle rules, independently of the score arithmetic."""

from itertools import product
from pathlib import Path
import re

# The fourth possible black label (Bbare and Special) is also allowed.
BLACK = ("br", "bs", "or", "os")
WHITE = ("bn", "on", "of")


def vertex(a):
    if a in BLACK:
        labels = {"cb", "Bbare" if a[0] == "b" else "Bother",
                  "Regular" if a[1] == "r" else "Special"}
        if a == "or":
            labels.add("NonBareReg")
    else:
        assert a in WHITE
        labels = {"cw", "Wbare" if a[0] == "b" else "Wother",
                  "Near" if a[1] == "n" else "Far"}
    return frozenset(labels)


def rules():
    # Only the two elementary binary operations on alternating paths.
    # Tip, the triangle and the cycles with 7 or 9 vertices are separate.
    source = Path(__file__).with_name("check_odd_cycle_gap.cpp").read_text()
    result = {"join": [], "connect": []}
    for line in source.splitlines():
        if line.strip().startswith(("join(", "connect(")):
            match = re.fullmatch(r"\s*(join|connect)\(([^;]+)\);", line)
            assert match, line
            args = match[2].replace("prev[", "").replace("]", "").split(",")
            assert len(args) == 3 and all(a.isalpha() for a in args)
            result[match[1]].append(tuple(args))
    assert len(result["join"]) == 32 and len(result["connect"]) == 12
    return result["join"], result["connect"]


JOIN, CONNECT = rules()


def extend(a, suffix):
    if not suffix:
        return vertex(a)
    return frozenset(t for x, y, t in JOIN if x in vertex(a) and y in suffix)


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
            return (ok(extend(a, normal), other, "White")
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
    for n in (7, 9):
        for cut, first in product(range(n), (1, -1)):
            mid = n // 2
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


if __name__ == "__main__":
    print("interior", *interior())
    print("endpoints", *endpoints())
    print("cuts", cuts())
