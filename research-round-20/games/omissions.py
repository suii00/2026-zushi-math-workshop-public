"""Check single-option omissions using the period certificate from round 18."""
from pathlib import Path

certificate = Path(__file__).resolve().parents[2] / "research-round-18/games/auxiliary.log"
records = [s.split() for s in certificate.read_text().splitlines() if s.startswith("b ")]
assert [int(s[1]) for s in records] == list(range(121))
start = max(int(s[8]) for s in records) + 240
period = 384
assert all(period % int(s[6]) == 0 for s in records)
assert period % 128 == 0
rows = [[] for _ in records]
history = [set() for _ in records]
counts = [0]*len(rows)
terminal = [set() for _ in records]


def modulus_for_one_stone(b):
    if b & (b-1) == 0:
        return b
    if b in (12, 48):
        return 4
    return 2


for c in range(start + period):
    column = set()
    for b, row in enumerate(rows):
        v = 1 + (b ^ c)
        while v in column or v in history[b] or (v ^ b) <= c or (v ^ c) <= b:
            v += 1
        assert v <= b + c + 1
        if c >= start and b:
            m = 1 << b.bit_length()
            if b % 2:
                assert v == b+c+1
            def unique(w):
                return w not in history[b] and (w ^ c) > b
            # All center-deletion moves attaining c+b must erase the center only.
            needed = rows[b-1][c] < v and unique(rows[b-1][c])
            if b % 2 == 0:
                assert needed == (v == c+b+1 and row[c-1] < c+b and (b & c) != 0)
                modulus = modulus_for_one_stone(b)
                assert needed == ((c+1) % modulus == 0 and (b & c) != 0), (b, c)
            counts[b] += needed
            if c % m == m-1:
                ids = tuple(i for i in range(b) if unique(rows[i][c]))
                terminal[b].add(ids)
                assert (b-1 in ids) == (b % 2 == 0)
        row.append(v)
        history[b].update((b ^ c, v))
        column.add(v)

for b in range(1, len(rows)):
    if b % 2:
        assert counts[b] == 0 and terminal[b] == {()}
    else:
        print("b", b, "essential b-1 per", period, counts[b], "terminal sets",
              sorted(terminal[b]))
print("window", start, start+period-1, "odd rows all redundant", len(rows)//2)
