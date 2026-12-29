"""Rule out optimal external word UD in three families."""

import sys
from heapq import heappop, heappush
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean/edge-loss"))
from check_block_cost import advance, check as check_original, moves, required


def check(label, n, edges, joint, children, b):
    for kind in ("record", "game"):
        check_original(label, n, edges, joint, children, "record", b, kind)
    steps = list(moves(n, edges, joint, children, "record"))
    start = ((1 << n) - 1, "", (0,) * children)
    dist = {start: 0}
    pending = [(0, start)]
    scores = []
    while pending:
        cost, state = heappop(pending)
        if dist[state] < cost:
            continue
        mask, word, sub = state
        if (word == "UD" and all(sub)
                and all(not (mask >> i & mask >> j & 1) for i, j in edges)):
            allowed = (0,) if mask >> joint & 1 else (0, 1)
            extra = sum(min(required("record", q, r) for r in allowed) for q in sub)
            scores.append(b - n - mask.bit_count() + cost + extra)
        for take, put, length, op, updates in steps:
            if mask & take != take or mask & put or not "UD".startswith(word + op):
                continue
            if any(not sub[i] and letter not in "DU" for i, letter in updates):
                continue
            assert length >= 0
            records = list(sub)
            for i, letter in updates:
                records[i] = advance("record", records[i], letter)
            end = (mask ^ take ^ put, word + op, tuple(records))
            if end not in dist or cost + length < dist[end]:
                dist[end] = cost + length
                heappush(pending, (cost + length, end))
    assert all(score >= 3 for score in scores)
    print(label, "states", len(dist), "terminal", len(scores),
          "min E", min(scores, default="unreachable"))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    short = [(1, 2), (2, 3), (3, 4)]
    check("T4", 6, [(0, 1), *short, (1, 5)], 0, 0, 7)
    arms = [(1, i) for i in (2, 5, 8)]
    arms.extend((i, i+1) for i in (2, 3, 5, 6, 8, 9))
    check("T3", 11, [(0, 1), *arms], 0, 0, 11)
    check("join", 5, [(0, 1), (1, 2), (2, 3), (1, 4)], 3, 2, 3)
