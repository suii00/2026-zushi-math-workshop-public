"""Try a further fixed-radius lift of each explicitly verified child cut."""
import csv
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-3/words-sequences"))
from lift_cubes import adjust, counts, expand


def main():
    word = b"0"
    for _ in range(10):
        word = expand(word)
    z = counts(word,48)
    child = expand(word)
    zeros, ones = counts(child,48), counts(child,49)
    print("d\te\tchild10_start\tchild10_period\tchild11_start\tchild11_period\tmax_shift")
    with Path(__file__).with_name("alternate-parents.tsv").open() as f:
        for data in csv.DictReader(f,delimiter="\t"):
            r = {k:int(v) for k,v in data.items()}
            d,e,s,h = (r[k] for k in ("d","e","child_start","child_period"))
            if s<0:
                continue
            ends = [3*t+z[t] for t in range(s,s+3*h+1,h)]
            hit = adjust(child,zeros,ones,(d,e),ends,128)
            if hit is None:
                print(d,e,s,h,-1,-1,-1,sep="\t")
                continue
            gap,t,p = hit
            blocks = [child[t+j*p:t+(j+1)*p] for j in range(3)]
            assert all(len(w)==p for w in blocks) and len({d*w.count(b"0")+e*w.count(b"1") for w in blocks})==1
            print(d,e,s,h,t,p,gap,sep="\t")


if __name__ == "__main__":
    main()
