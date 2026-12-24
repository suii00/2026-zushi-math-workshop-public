"""Directly recount both levels of every witness; check every missed parent."""
import csv
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-3/words-sequences"))
from lift_cubes import adjust, counts, expand


def equal_weights(word, start, period, d, e):
    blocks = [word[start+i*period:start+(i+1)*period] for i in range(3)]
    return (period > 0 and all(len(block) == period for block in blocks)
            and len({d*b.count(b"0") + e*b.count(b"1") for b in blocks}) == 1)


def main():
    parent = b"0"
    for _ in range(9):
        parent = expand(parent)
    child = expand(parent)
    zeros, ones = counts(parent, 48), counts(parent, 49)
    cz, co = counts(child, 48), counts(child, 49)
    old = {tuple(map(int, line.split()[:2])) for line in
           (ROOT / "research-round-2/words/08-directions.tsv").read_text().splitlines()[1:]}
    seen = set()
    original = rescued = exhausted = 0
    with Path(__file__).with_name("alternate-parents.tsv").open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            r = {k: int(v) for k, v in row.items()}
            d, e = r["d"], r["e"]
            assert (d, e) not in seen
            seen.add((d, e))
            s, h = r["parent_start"], r["parent_period"]
            u, p = r["child_start"], r["child_period"]
            if s >= 0:
                assert s >= 0 and 4096 <= h <= 4108 and u >= 0
                assert equal_weights(parent,s,h,d,e) and equal_weights(child,u,p,d,e)
                ends = [3*j+zeros[j] for j in range(s,s+3*h+1,h)]
                assert max(abs(t-(u+i*p)) for i,t in enumerate(ends)) == r["max_shift"] <= 128
                original += r["original_lifts"]
                rescued += 1-r["original_lifts"]
                continue
            weights = [d*z+e*o for z,o in zip(zeros,ones)]
            parents = 0
            for h in range(4096,4109):
                for s in range(len(parent)-3*h+1):
                    a,b,c,fourth = (weights[s+j*h] for j in range(4))
                    if a+c != 2*b or b+fourth != 2*c:
                        continue
                    ends = [3*j+zeros[j] for j in range(s,s+3*h+1,h)]
                    assert adjust(child, cz, co, (d,e), ends, 128) is None
                    parents += 1
            assert parents == r["parent_count"]
            exhausted += parents
    assert seen == old
    print("directions", len(seen), "original", original, "rescued", rescued,
          "no_lift", len(seen)-original-rescued, "exhausted_parents", exhausted)


if __name__ == "__main__":
    main()
