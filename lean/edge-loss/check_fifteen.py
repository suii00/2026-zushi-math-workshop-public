"""Check the three equalities through order 15, including the C++ vertex labels."""

from pathlib import Path
import re

from check_small_fans import PATTERNS, tables, terminals
from check_unicyclic_small import replay_and_audit, solve_component


def witness():
    text = Path(__file__).with_name("UnicyclicSharp.md").read_text(encoding="utf-8")
    line, = re.findall(r"^D(?: \(\d+,\d+,\d+\)){8}$", text, re.MULTILINE)
    jumps = [tuple(map(int, step[1:-1].split(","))) for step in line.split()[1:]]
    return [("D", 0)] + [("J", *step) for step in jumps]


def cpp_edges(name):
    # Only the three explicit initializer lists in the C++ checker.
    text = Path(__file__).with_name("check_unicyclic_sharp.cpp").read_text(encoding="utf-8")
    body, = re.findall(r"\b" + name + r"\s*=\s*\{([^;]*)\}\s*;", text)
    pair = re.compile(r"\{\s*(\d+)\s*,\s*(\d+)\s*\}")
    assert not pair.sub("", body).replace(",", "").strip()
    return [tuple(sorted((int(u), int(v)))) for u, v in pair.findall(body)]


def check_rows(n, edges, alpha):
    independent, ends = terminals(n, edges)
    _, sizes, _ = tables(n)

    def largest(states):
        return max(k for k, group in enumerate(sizes) if group & states)

    assert largest(independent) == alpha
    scores = {w: n + 5 * (largest(states) - alpha) for w, states in ends.items()}
    rows = [sum(scores[w] for w in row) for row in PATTERNS]
    assert rows == [-5, 0, -5, 0, -10, -5, -5, 0]
    return rows


def check_square():
    edges = cpp_edges("g_sq5")
    assert sorted(edges) == [(0, 1), (1, 2), (1, 4), (2, 3), (3, 4)]
    alpha, m, d, _ = solve_component(5, edges)
    assert (alpha, m, d) == (3, 3, 1)
    rows = check_rows(5, edges, alpha)
    print(f"beta=1 alpha={alpha} m={m} d={d} rows={rows}")


def check(extra):
    edges = [(0, 1), (1, 2), (1, 3), (3, 4)] + extra
    for b in (5, 10):
        edges.extend([(4, b), (b + 1, b + 4)])
        edges.extend((i, i + 1) for i in range(b, b + 4))

    alpha, m, d, _ = solve_component(15, edges)
    assert (alpha, m, d) == (9, 9, 3)
    end = (0, 2, 3, 5, 10, 12)
    path = witness()
    final = sum(1 << v for v in end)
    replay_and_audit(15, edges, 0, alpha, m, final, path)

    # The tricyclic C++ graph interchanges vertices 3 and 4 of the text.
    label = list(range(15))
    if extra:
        label[3], label[4] = 4, 3
    literal = cpp_edges("g_tri15" if extra else "g_bi15")
    mapped = [tuple(sorted((label[u], label[v]))) for u, v in edges]
    assert sorted(mapped) == sorted(literal)
    steps = [(op, *(label[v] for v in sites)) for op, *sites in path]
    mask = sum(1 << label[v] for v in end)
    replay_and_audit(15, literal, 0, alpha, m, mask, steps)

    rows = check_rows(15, edges, alpha)
    print(f"beta={len(edges) - 14} alpha={alpha} m={m} d={d} rows={rows}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_square()
    check([])
    check([(2, 4)])
