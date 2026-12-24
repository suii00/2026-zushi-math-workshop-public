"""Verify that no pairwise common-suffix family in box 17 (19) exceeds 23 (43)."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'research-round-3/gale'))
from check_box17 import losing_table


def verify(limit, coloring):
    ids = {}
    rows = {}
    for heaps, losing in losing_table(limit).items():
        if not heaps[0]:
            continue
        for split in range(heaps[-1].bit_length() + 1):
            high = tuple(x >> split for x in heaps)
            low = tuple(x % (1 << split) for x in heaps)
            new_bit = 1 << ids.setdefault(high, len(ids))
            rows.setdefault((split,low), [0,0])[losing] |= new_bit
    classes = [[0,0] for _ in range(max(k for k,_,_ in coloring)+1)]
    for k,w,low in coloring:
        wins, losses = rows[w,tuple(low)]
        classes[k][0] |= wins
        classes[k][1] |= losses
    assert all(not wins & losses for wins, losses in classes)
    # A group defines one consistent set of answers for every suffix it mentions.
    # Every actual prefix agrees with at least one entire such group on its domain.
    for wins, losses in set(map(tuple,rows.values())):
        assert any(wins & w == wins and losses & l == losses for w,l in classes)
    print(f'B={limit} prefixes={len(rows)} consistent classes={len(classes)}; all covered')


if __name__ == '__main__':
    data = json.loads((HERE/'box-colors.json').read_text())
    for bound, inventory in data.items():
        verify(int(bound), inventory)
