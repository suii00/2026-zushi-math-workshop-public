"""Check marked counts and replay witnesses by forward play. Python 3.12."""

from functools import cache
from pathlib import Path
import subprocess
import sys

from check_atlas import compute, forests


def marked(n, k, prune):
    """Average the identity and reversal fixed counts independently of the generator."""
    @cache
    def assignments(i, remaining, flip):
        if i == ((k+1)//2 if flip else k):
            return int(remaining == 0)
        step = 2 if flip and 2*i != k-1 else 1
        total = 0
        for r in range(remaining//step + 1):
            choices = forests(r, r)
            if prune and i in (0, k-1):
                if r:
                    choices -= forests(r-1, r-1)
            elif prune and k == 4 and not r:
                choices = 0
            total += choices * assignments(i+1, remaining-step*r, flip)
        return total

    result = assignments(0, n-k, False) + assignments(0, n-k, True)
    assert result % 2 == 0
    return result//2


def replay(n, k, f, h, code):
    assert len(code) == k
    edges = [(i, i+1) for i in range(k-1)]
    for i, branch in enumerate(code):
        path = [i]
        for char in branch:
            if char == "(":
                v = len(edges)+1
                edges.append((path[-1], v))
                path.append(v)
            elif char == ")":
                path.pop()
            else:
                assert branch == "-"
        assert path == [i]
    assert len(edges) == n-1
    assert max(compute(n, edges)[0]) == h
    assert max(compute(n, edges + [(0, k-1)])[0]) == f


def check_even():
    for k in (6, 8, 10, 12):
        edges = [(i, i+1) for i in range(k-1)]
        edges += [(1, k), (1, k+5), (k-2, k+6)]
        edges += [(i, i+1) for i in range(k, k+4)]
        h = max(compute(k+7, edges)[0])
        f = max(compute(k+7, edges + [(0, k-1)])[0])
        assert (f, h) == (k//2+3, k//2+5)
        print("even", k, f, h, flush=True)


def run(executable):
    # Cycle length -> (upper order to check, hit count at that order).
    limits = {3: (9, 1), 5: (12, 1), 6: (13, 3), 7: (15, 1), 8: (15, 4),
              9: (16, 2), 10: (17, 6), 11: (17, 1), 12: (18, 1),
              13: (19, 3), 14: (20, 4), 4: (20, 0)}
    for k, (end, expected) in limits.items():
        command = [executable, str(k), str(end), str(k), str(k)]
        output = subprocess.check_output(command, text=True)
        order = k
        first = None
        for line in output.splitlines():
            kind, *fields = line.split()
            if kind == "hit":
                n, length, f, h = map(int, fields[:4])
                assert length == k and n == order == end and h == f+2
                if first is None:
                    replay(n, k, f, h, fields[4:])
                    first = (f, h)
                continue
            assert kind == "summary"
            n, length, count, candidates, hits = map(int, fields)
            assert n == order and length == k
            assert count == marked(n, k, False)
            assert candidates == marked(n, k, True)
            if order < end:
                assert hits == 0
            else:
                print(k, end, count, candidates, hits, first, flush=True)
                assert hits == expected and bool(hits) == bool(first)
            order += 1
        assert order == end+1


if __name__ == "__main__":
    check_even()
    replay(14, 7, 7, 8, ['-', '((((()))))', '-', '-', '-', '(())', '-'])
    run(Path(sys.argv[1]).resolve())
