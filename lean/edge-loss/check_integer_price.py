"""Finite part of the packet proof on the full rational interval [3/2, 2]."""

from collections import deque
from itertools import product


def move(word, left, right):
    state = left
    result = []
    for letter in word:
        if letter == "R":
            if state:
                result.append("E")
            state = 1
        else:
            if not state:
                result.append("F")
            if letter in "FE":
                result.append("S" if letter == "F" else "R")
            state = 0
    if state == right:
        result.append("E" if state else "F")
    return "".join(result)


def cancel(a, b):
    while a and b and a[0] == b[0]:
        a, b = a[1:], b[1:]
    while a and b and a[-1] == b[-1]:
        a, b = a[:-1], b[:-1]
    return a, b


def difference(u, v):
    # Delta J_q = a + b*q
    f, s, e, r = (v.count(x) - u.count(x) for x in "FSER")
    return s + 2 * e - r, f - e


def minimum_twice(a, b):
    return min(2 * a + 3 * b, 2 * a + 4 * b)


def check_packets():
    seen = {("", "FE"), ("", "EF")}
    todo = deque(sorted(seen))
    exits = 0
    while todo:
        u, v = todo.popleft()
        a, b = difference(u, v)
        assert minimum_twice(a, b) >= 0
        for left, right in product(range(2), repeat=2):
            x, y = (move(word, left, right) for word in (u, v))
            assert difference(x, y) == (
                b + 2 * (y.count("E") - x.count("E")), a + b)
            p = cancel(x, y)
            n = p[0].count("E") + p[0].count("R")
            if minimum_twice(*difference(*p)) >= 8 * n + 24:
                exits += 1
            elif p not in seen:
                seen.add(p)
                todo.append(p)
    print("packets", len(seen), "transitions", 4 * len(seen), "large", exits)


def check_swap():
    tests = 0
    for length in range(7):
        for letters in product("FSER", repeat=length):
            tail = "".join(letters)
            if tail.startswith("R"):
                continue
            for next_goal in ((0, 1) if tail else (0,)):
                u, v = ("SFE" + tail, "SEF" + tail)
                for goal in (next_goal, 1-next_goal):
                    u, v = (move(word, 1, 1-goal) for word in (u, v))
                a, b = ("SFFSS", "SSFFS") if tail else ("SFFS", "SSFF")
                assert u.startswith(a) and v.startswith(b)
                assert u[len(a):] == v[len(b):]
                tests += 1
    print("two lifts after the exchange", tests)


def check_last_weights():
    tests = 0
    for length in range(2, 11):
        for letters in product("FS", repeat=length):
            u = "".join(letters)
            f, s = u.count("F"), u.count("S")
            for p, q in product(range(2), repeat=2):
                v = move(move(u, 1, 1-p), 1, 1-q)
                assert 3*v.count("F") + 2*v.count("S") == (
                    8*f + 5*s + 5*p + 3*q - 8)
                tests += 1
    print("last two positions", tests)


if __name__ == "__main__":
    check_packets()
    check_swap()
    check_last_weights()
