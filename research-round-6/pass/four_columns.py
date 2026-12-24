"""Refine the verified length-0..3 signatures by exact length-4 continuations."""
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-4/pass"))
from large_witnesses import representatives
from make_certificate import pass_table


def signatures(table, d):
    size = 1 << d
    masks = {}
    for a in range(64 * size):
        for b in range(64 * size):
            c = table[a][b]
            if c >= 64 * size:
                continue
            code = (a // size) * 65536 + (b // size) * 256 + c // size
            pos = (size * size - 1 - (a % size) * size - b % size) * size + c % size
            masks[code] = masks.get(code, 0) | (1 << pos)
    return masks


def main():
    table = pass_table(1024)
    old, split = representatives(table)
    split = set(split)
    old_keys = {(s, t) for s, t, _ in old}
    sig = [signatures(table, d) for d in range(5)]
    refinements = defaultdict(dict)
    for a in range(64):
        for b in range(64):
            for c in range(64):
                code = a*65536 + b*256 + c
                s = sig[0].get(code, 0) + 2*sig[1].get(code, 0) + 512*sig[2].get(code, 0)
                key = (s, sig[3].get(code, 0) if s in split else 0)
                assert key in old_keys
                refinements[key].setdefault(sig[4].get(code, 0), code)
    additions = sum(len(v)-1 for v in refinements.values())
    print("old", len(old), "refined classes", sum(len(v)>1 for v in refinements.values()),
          "additional states", additions, "combined", len(old)+additions)
    empty = refinements[0,0]
    print("old all-zero class splits into", len(empty), "distinct four-column profiles")
    results = sorted(empty.items())
    for mask, code in results[:6]:
        print("zero-class four-column witness:", code//65536, (code//256)%256, code%256,
              "accepted suffixes",bin(mask).count("1"),"first set bit",(mask & -mask).bit_length()-1)
    # A compact, exact list of representatives; the verifier recomputes each profile.
    Path(__file__).with_name("zero_class.txt").write_text("".join(f"{code}\n" for _, code in results))


if __name__ == "__main__":
    main()
