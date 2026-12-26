"""Enumerate minimum exterior words on the five- and fifteen-vertex boards."""

from functools import cache


def check(internal_edge):
    h = 1 if internal_edge is None else 3
    edges = [(5 * i + u, 5 * i + v) for i in range(h)
             for u, v in ((0, 1), (1, 2), (1, 3), (3, 4), (2, 4))
             if i or internal_edge is not False or (u, v) != (2, 4)]
    if h > 1:
        edges += [(4, 5), (4, 10)]
    directed = edges + [(v, u) for u, v in edges]
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    steps = [((1 << u) | (1 << v), 1 << w, "")
             for u, v in directed for b, w in directed if b == v and u != w]
    assert [v for u, v in directed if u == 0] == [1]
    steps += [(0, 1, "C"), (1, 0, "D"), (3, 0, "U"), (1, 2, "L")]
    result = set()
    extra = ("UL", "UCD", "UCL", "DC", "DL")

    @cache
    def independent(mask):
        return all(mask & pair != pair for pair in edge_masks)

    @cache
    def explore(mask, cost, word):
        if independent(mask):
            result.add((cost, word, mask & 1))
        for take, fill, letter in steps:
            total = cost + (letter != "C")
            if total > 3 * h + 1 or mask & take != take or mask & fill:
                continue
            new = word + letter
            if total <= 3 * h or any(w.startswith(new) for w in extra):
                explore(mask ^ take ^ fill, total, new)

    full = (1 << (5 * h)) - 1
    explore(full, 0, "")
    expected = (("D", 1), ("U", 0), ("U", 1), ("UC", 0), ("UC", 1),
                ("UCC", 1), ("UCU", 0), ("UCUC", 1))
    least = {e for e in result if e[0] <= 3 * h}
    assert least == {(3 * h, w, bit) for w, bit in expected}
    assert {w for _, w, _ in result} >= set(extra)
    alpha = max(s.bit_count() for s in range(full + 1) if independent(s))
    assert alpha == 3 * h
    print("n", h * 5, "edges", len(edges), "alpha", alpha,
          "m", min(row[0] for row in result), "minimum pairs", len(least), "extra words", len(extra))
    explore.cache_clear()
    independent.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for edge in (None, False, True):
        check(edge)
