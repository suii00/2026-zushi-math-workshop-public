"""Packet proof for the weighted effect of inserting FE or EF.

Pairs (a,b) denote a + b*phi. No rounding is used.
"""

from collections import deque
from itertools import product


def nonnegative(a, b):
    # Twice the value equals 2a+b + b sqrt(5).
    c = 2 * a + b
    if b >= 0:
        return c >= 0 or c * c <= 5 * b * b
    return c >= 0 and c * c >= 5 * b * b


def price(word):
    return (word.count("S") + 2 * word.count("E") - word.count("R"),
            word.count("F") - word.count("E"))


def difference(u, v):
    a, b = price(u)
    c, d = price(v)
    return c - a, d - b


def large(u, v):
    a, b = difference(u, v)
    # 2 phi (e + r) + 2 phi^3.
    return nonnegative(a - 2, b - 2 * (u.count("E") + u.count("R")) - 4)


def gap(x, y):
    if x != y:
        return ""
    return "E" if x else "F"


def packet(left, word, right):
    out = ""
    for letter in word:
        t = letter == "R"
        out += gap(left, t)
        out += {"S": "", "F": "S", "E": "R", "R": ""}[letter]
        left = t
    return out + gap(left, right)


def trim(u, v):
    while u and v and u[0] == v[0]:
        u, v = u[1:], v[1:]
    while u and v and u[-1] == v[-1]:
        u, v = u[:-1], v[:-1]
    return u, v


def main():
    seen = {("", "FE"), ("", "EF")}
    q = deque(sorted(seen))
    leaves = 0
    while q:
        u, v = q.popleft()
        a, b = difference(u, v)
        assert nonnegative(a, b)
        for left, right in product((False, True), repeat=2):
            x, y = packet(left, u, right), packet(left, v, right)
            assert difference(x, y) == (
                b + 2 * (y.count("E") - x.count("E")), a + b)
            p = trim(x, y)
            if large(*p):
                leaves += 1
            elif p not in seen:
                seen.add(p)
                q.append(p)
    print("states", len(seen), "transitions", 4 * len(seen), "large", leaves)


if __name__ == "__main__":
    main()
