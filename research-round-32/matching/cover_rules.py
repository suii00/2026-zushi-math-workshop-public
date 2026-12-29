"""Generate legal inequalities for the cover-number bound on rooted trees."""

import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean/edge-loss"))
import audit_tree_rules as local

local.WORDS = ("", *"D U DC DD DL DU UC UD UL DLC UCC UCD UCL UCU UCUC DDD DUC DLL DLD".split())
SAVED = ("D,U_ D,UC D,UCU_ U_,DD U_,DL U_,DL_ "
         "D,DUC UL_,U_ U_,UD_ D,U U_,DU_ U_,DD_").split()
S = 2 * len(local.WORDS)


def main():
    # Slot 2*i allows either final root state. Slot 2*i+1 requires a hole.
    inputs = [set() for _ in range(S)]
    for out, i, j in local.generate():
        inputs[2*out].update(((2*i+1, 2*j), (2*i, 2*j+1)))
        inputs[2*out+1].add((2*i+1, 2*j))
    saved = {tuple(sorted(local.index(w) for w in pair.split(","))): S+i
             for i, pair in enumerate(SAVED)}
    for pair in saved:
        print("A", *pair)
    for k, rules in enumerate(inputs):
        for i, j in sorted(rules):
            print("S", k, i, j)

    def encode(i, j):
        pair = tuple(sorted((i, j)))
        return (saved[pair], -1) if pair in saved else pair

    # Only pairs using a saved sum can improve the separate lower bounds.
    combined = set()
    for k, (i, j) in enumerate([*zip(range(S), range(S)), *saved]):
        for (a, b), (c, d) in product(inputs[i], inputs[j]):
            left, right = encode(a, c), encode(b, d)
            if left[1] < 0 or right[1] < 0:
                combined.add((k, *left, *right))
    for row in sorted(combined):
        print("P", *row)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
