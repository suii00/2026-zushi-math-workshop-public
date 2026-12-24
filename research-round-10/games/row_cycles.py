"""Identify an eight-step return map doubling the period of a slice."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-7/games'))
from diagonal import tables

start, period, width = 34, 16, 9
side = start + period + width
rows = tables(7, side - 1)
offsets = [(0, 0)] + [(d, 0) for d in range(1, width+1)] + [(0, d) for d in range(1, width+1)]


def vector(row, phase):
    h = start + phase % period
    return tuple(row[(h + du)*side + h + dv] for du, dv in offsets)


def cyclic_period(word):
    return next(p for p in (1, 2, 4, 8, 16) if word[p:] + word[:p] == word)


for key, row in rows.items():
    word = [vector(row, h) for h in range(period)]
    if cyclic_period(word) != 16:
        continue
    # The static forcing ORs masks from neighbors with a smaller fixed heap.
    forcing = [[0] * len(offsets) for h in range(period)]
    for k, i in enumerate((0, 1, 2, 4)):
        if not key[k]:
            continue
        prev = list(key)
        prev[k] -= 1
        mask = 1 << i | 1 << ((i-1) % 6)
        for h in range(period):
            for j, x in enumerate(vector(rows[tuple(prev)], h)):
                forcing[h][j] |= x & mask
    if cyclic_period(forcing) > 8:
        continue
    def step(previous, forced):
        previous = dict(zip(offsets,previous))
        current = {}
        for (du,dv),base in zip(offsets,forced):
            # Decrementing a minimum coordinate drops to the previous diagonal.
            from_u = previous[0,min(width,dv+1)] if du==0 else current[du-1,dv]
            from_v = previous[min(width,du+1),0] if dv==0 else current[du,dv-1]
            current[du,dv] = base | (from_u & 12) | (from_v & 48) or 127
        return tuple(current.values())

    state = word[0]
    for h in range(1,17):
        state = step(state,forcing[h % period])
        assert state == word[h % period]
    cold = [[x == 127 for x in v] for v in word]
    witness = next((h,offsets[j],x,y) for h in range(8)
                   for j,(x,y) in enumerate(zip(word[h],word[h+8])) if (x==127) != (y==127))
    print('slice', key, 'forcing period', cyclic_period(forcing), 'labels 16',
          'P period', cyclic_period(cold), '8-step contrast (phase,offset,labels)', witness)
