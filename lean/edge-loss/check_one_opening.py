"""Replace each play with two U moves in check_stretch --cut by one with
a single opening, preserving every extendible segment and paying one more.
"""
from collections import Counter
from functools import cache
from pathlib import Path
import re
import sys


PLAYS = {
    "331131313": [
        (24, 5, -1), (10, 11, 5), (0, 9, 10), (7, 6, 0), (0, 8, 7),
        (22, 23, 24), (24, 5, 11), (12, 1, 22), (21, 4, 12), (10, 11, 5),
        (20, 3, 21), (18, 19, 20), (2, 17, 4), (21, 4, 17), (15, 14, 2),
        (16, 2, 14),
    ],
    "3334333334": [
        (19, 6, -1), (17, 18, 19), (1, 16, 17), (14, 13, 1), (2, 15, 14),
        (12, 1, 13), (13, 14, 15), (21, 20, 2), (2, 15, 14), (10, 11, 12),
        (7, 0, 10), (9, 8, 7), (37, 38, 6), (6, 19, 18), (35, 36, 37),
        (26, 3, 35), (24, 23, 3), (35, 3, 26), (27, 26, 3), (5, 28, 27),
        (33, 32, 5), (34, 5, 32), (4, 25, 24), (30, 29, 4), (31, 4, 29),
        (17, 18, 19),
    ],
    "3334311334": [
        (34, 6, -1), (18, 19, 6), (16, 17, 18), (32, 33, 34), (34, 6, 19),
        (3, 31, 32), (4, 23, 3), (24, 3, 23), (26, 27, 4), (25, 4, 27),
        (18, 19, 6), (30, 5, 24), (28, 29, 30), (12, 1, 16), (14, 13, 1),
        (16, 1, 12), (2, 15, 14), (11, 12, 1), (0, 10, 11), (8, 9, 0),
        (7, 0, 9), (21, 22, 2), (2, 20, 21),
    ],
    "3114333334": [
        (15, 6, -1), (13, 14, 15), (1, 12, 13), (2, 11, 1), (17, 18, 2),
        (2, 16, 17), (10, 1, 11), (9, 0, 10), (7, 8, 9), (33, 34, 6),
        (6, 15, 14), (13, 14, 15), (31, 32, 33), (22, 3, 31), (24, 23, 22),
        (28, 5, 24), (30, 29, 28), (20, 19, 3), (3, 22, 23), (24, 23, 22),
        (4, 21, 20), (26, 25, 4), (27, 4, 25),
    ],
}


def verify(core, word, old):
    row, v, root, *codes = map(int, core.split())
    assert len(codes) == len(word) == v+3
    n = v+sum(map(int, word))
    adj = [set() for _ in range(n)]
    segment = {}
    for j, (code, size) in enumerate(zip(codes, map(int, word), strict=True)):
        a, b = divmod(code, 10)
        for w in (*range(v, v+size), b):
            assert w != a and w not in adj[a]
            adj[a].add(w)
            adj[w].add(a)
            segment[frozenset((a, w))] = j
            a = w
        v += size
    assert len(segment) == n+3

    @cache
    def independent(s):
        if not s:
            return 0
        i = min(s)
        other = s-{i}
        return max(independent(other), 1+independent(other-adj[i]))

    def replay(steps, expected):
        assert steps[0][2] == -1
        uses = Counter()
        middle = {}
        pegs = set(range(n))
        count = 0
        for a, b, c in steps:
            assert a in adj[b] and {a, b} <= pegs
            if c == -1:
                assert b == root
                count += 1
            else:
                assert c in adj[b] and c not in pegs
                pegs.add(c)
            pegs.difference_update((a, b))
            for u in ((a,) if c == -1 else (a, c)):
                e = frozenset((u, b))
                uses[e] += 1
                middle[e] = b
        assert count == expected and all(not (adj[i] & pegs) for i in pegs)
        return {segment[e] for e in segment if uses[e] == 1 and middle[e] not in pegs}

    alpha = independent(frozenset(range(n)))
    new = PLAYS[word]
    assert replay(old, 2) <= replay(new, 1)
    assert len(new) == len(old)+1
    d = len(new)+alpha-n
    assert 5*d <= n+1 and d <= 10
    print(row, word, n, alpha, len(new), d)


def main():
    cores = Path(sys.argv[1]).read_text().splitlines()
    assert len(cores) == 685
    index = 0
    seen = set()
    lines = sys.stdin.read().splitlines()
    for line in lines:
        if line.startswith('additional U '):
            word = line.split()[6]
            assert word not in seen and word in PLAYS
            steps = [tuple(map(int, m.split(',')))
                     for m in re.findall(r'\(([^)]+)\)', line)]
            verify(cores[index], word, steps)
            seen.add(word)
        elif line.startswith('row '):
            index += 1
            assert line.startswith(f'row {cores[index-1].split()[0]} template {index} ')
    assert index == 685 and seen == set(PLAYS)
    assert lines[-2] == "multiple 4 extra 4" and "plays 13745372" in lines[-1]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    main()
