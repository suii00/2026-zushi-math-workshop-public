"""Solve complete games, without using the crossing or price tables."""
from collections import Counter
from itertools import product

from check_distance_small import boards, numbers


def cross(n, edges, u, k, diagonal):
    y = n+k
    g = edges+[(u, i) for i in range(n, y)]+[(y, i) for i in range(n, y)]
    if diagonal:
        g.append((u, y))
    return y+1, g, y


def game(n, g, x, count, key):
    _, _, d = numbers(n, g, x)
    assert 5*d <= n, (n, g, x, d)
    count[key] += 1


def main():
    count = Counter()
    for n in range(1, 5):
        for g in boards(n):
            for k, chord in product((2, 3), (False, True)):
                m, a, y = cross(n, g, 0, k, chord)
                game(m, a, y, count, "end")
                game(m+1, a+[(y, m)], m, count, "leaf")
                game(m+3, a+[(y, m), (m, m+1), (m, m+2)],
                     m+2, count, "fork")
    for k in (4, 5, 6, 7, 8):
        for g in boards(3):
            m, a, y = cross(3, g, 0, k, False)
            game(m+1, a+[(y, m)], m, count, "wide")
    for first, last, shape in product((2, 3), (2, 3), ("none", "keep", "move")):
        for diagonal in (False, True):
            m, a, y = cross(2, [(0, 1)], 0, first, diagonal)
            if shape != "none":
                a.append((y, m))
                if shape == "move":
                    y = m
                m += 1
            m, a, y = cross(m, a, y, last, not diagonal)
            game(m+1, a+[(y, m)], m, count, "twice")
    print("games", count.total(), sorted(count.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
