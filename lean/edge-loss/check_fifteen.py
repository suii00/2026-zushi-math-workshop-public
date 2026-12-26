"""Replay the published witness and independently check both 15-vertex equalities."""

from pathlib import Path
import re

from check_small_fans import PATTERNS, tables, terminals
from check_unicyclic_small import replay_and_audit, solve_component


def witness():
    text = Path(__file__).with_name("UnicyclicSharp.md").read_text(encoding="utf-8")
    line, = re.findall(r"^D(?: \(\d+,\d+,\d+\)){8}$", text, re.MULTILINE)
    jumps = [tuple(map(int, step[1:-1].split(","))) for step in line.split()[1:]]
    return [("D", 0)] + [("J", *step) for step in jumps]


def check(extra):
    edges = [(0, 1), (1, 2), (1, 3), (3, 4)] + extra
    for b in (5, 10):
        edges.extend([(4, b), (b + 1, b + 4)])
        edges.extend((i, i + 1) for i in range(b, b + 4))

    alpha, m, d, _ = solve_component(15, edges)
    assert (alpha, m, d) == (9, 9, 3)
    final = sum(1 << v for v in (0, 2, 3, 5, 10, 12))
    replay_and_audit(15, edges, 0, alpha, m, final, witness())

    # Check all eight rows, not only the maximum in check_unicyclic_sharp.cpp.
    independent, ends = terminals(15, edges)
    _, sizes, _ = tables(15)

    def largest(states):
        return max(k for k, group in enumerate(sizes) if group & states)

    assert largest(independent) == alpha
    scores = {w: 15 + 5 * (largest(states) - alpha) for w, states in ends.items()}
    rows = [sum(scores[w] for w in row) for row in PATTERNS]
    assert rows == [-5, 0, -5, 0, -10, -5, -5, 0]
    print(f"beta={len(edges) - 14} alpha={alpha} m={m} d={d} rows={rows}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check([])
    check([(2, 4)])
