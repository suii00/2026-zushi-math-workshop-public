"""Recompute each target with every single fixed-end move deleted separately."""
from itertools import islice
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "problems/01-circular-nim"))
from auxiliary_nim import grundy_columns

columns = list(islice(grundy_columns(64), 768))
for b in (1, 2, 4, 8, 16, 32, 64):
    count = 0
    for c in range(2*b-1, len(columns), 2*b):
        base = {col[b] for col in columns[:c]}
        base.update(i ^ c for i in range(b + 1))
        base.update(b ^ j for j in range(c + 1))
        for i in range(b):
            v = columns[c][i]
            assert v == c+i+1
            opts = base | set(columns[c][:i]) | set(columns[c][i+1:b])
            g = next(x for x in range(c+b+2) if x not in opts)
            assert g == (c+b+1 if i == 0 else c+i+1)
            count += 1
    print("b", b, "option deletions verified", count)
