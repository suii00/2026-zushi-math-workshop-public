"""Replay Walk.md, allowing a white vertex to occur repeatedly on the walk."""
from itertools import product

from check_route import Game


def check(whites, leaves):
    # The black on the step i to i+1 is i. Give whites disjoint labels.
    k = len(whites)
    ws = [k + x for x in whites]
    assert all(ws[i] != ws[i - 1] for i in range(k))
    black = set(range(k))
    extra = {max(ws) + 1 + i: i for i in leaves}
    target = set(ws) | set(extra)
    adj = {v: set() for v in target | black}
    for i in black:
        for w in (ws[i], ws[(i + 1) % k]):
            adj[i].add(w)
            adj[w].add(i)
    for w, i in extra.items():
        adj[i].add(w)
        adj[w].add(i)
    for p in adj:
        i = p if p in black else extra[p] if p in extra else ws.index(p)
        # A single ordinary hole. Keep exactly one white hole from
        # the first ordinary jump onwards.
        game = Game(adj, p)
        if p in black:
            game.jump((i - 1) % k, ws[i], i)
        if p in extra:
            game.jump(ws[(i + 1) % k], i, p)
        for j in range(i + (p in extra), i + k - (p in black)):
            game.jump(ws[(j + 1) % k], j % k, ws[j % k])
        assert game.pegs < target and len(game.pegs) == len(target) - 1
        assert game.cost == k + 1
        if p in ws:
            assert game.pegs == target - {p}
        if p in extra:
            continue
        # For a white on the tour, delete its preceding black.
        # For a black, delete the white just after it.
        i = (i + 1) % k if p in black else i
        other = ws[i] if p in black else (i - 1) % k
        game = Game(adj, p, other)
        for j in range(i, i + k - 1):
            game.jump(ws[(j + 1) % k], j % k, ws[j % k])
        assert game.pegs < target and len(game.pegs) == len(target) - 1
        assert game.cost == k
    return len(adj), k + len(set(ws))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    words = holes = roots = repeated = 0
    for n in range(2, 8):
        for seq in product(range(3), repeat=n):
            if any(seq[i] == seq[i - 1] for i in range(n)):
                continue
            a, b = check(seq, range(n))
            words += 1
            holes += a
            roots += b
            repeated += len(set(seq)) < n
    print("closed", words, repeated, holes, roots)
    print("gap", *check(range(30), (0, 29)))
