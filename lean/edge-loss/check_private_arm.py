"""Check the strengthened cut inequalities on every final rank-four source."""

from collections import Counter
from pathlib import Path
import sys

from check_private_cut import f, scores
from check_rank_three_small import PAIRS
from check_restored_neighbor import bounds as previous
from check_root_bundles import read_rows


BASE = {
    "chain": (12172,), "products": (4168,),
    "theta_contacts": (14499,), "mandatory_entry": (14036,), "optional_entry": (17208,),
    "split_pair": (11811,), "mixed_leaf": (11599,), "cycle_pair": (11649,),
    "leaf_parents": (11770,), "leaf_twins": (11687,), "paired_contacts": (1679,),
    "contact_sets": (487, 4249), "peel_contact": (549, 205), "wide_contacts": (549, 1786),
    "three_contacts": (487, 2417), "tricyclic_contact": (487, 1258),
}
CHANGES = {
    "theta_contacts": (14834,), "mandatory_entry": (14273,), "optional_entry": (17439,),
}


def load(root, private):
    out = set()
    for name, lengths in BASE.items():
        if private and name in CHANGES:
            lengths = CHANGES[name]
            name = "private_"+name
        with (root/(name+".rows")).open() as stream:
            for size in lengths:
                rows = read_rows(stream)
                assert len(rows) == size and all(len(v) == 41 for v in rows)
                out.update(v for v in rows if v[1] == -1000)
            assert not stream.read().strip()
    return out


def estimate(v):
    base, once = scores(v)[:2]
    assert PAIRS[0] == (2, 5)
    b = max(base, f(v, "U", False), (v[35]-5+1)//2)
    a = max(b, once)
    p = max(f(v, "D", False), f(v, "DD", False))
    q = f(v, "DU", False)+5
    lo = max(a, p+5, q, f(v, "DL", False), f(v, "UC", False)-5)
    return b, a, lo, max(a, p, q), max(b, p, q-5)


def sufficient(t, values):
    b, a, lo, mid, hi = values
    if not t:
        return b >= -2 and a >= 0
    return (b >= -7 and a >= -5 and lo >= -1 and mid >= -3 and hi >= -4
            and (lo >= 0 or b >= -5))


def check(root):
    for private in (False, True):
        rows = load(root, private)
        assert all(v[0] in (0, 1) for v in rows)
        counts = Counter()
        for v in rows:
            if not sufficient(v[0], previous(v)):
                counts["previous"] += 1
            if not sufficient(v[0], estimate(v)):
                counts["current"] += 1
        print("revised", private, "rows", len(rows), "weak", counts["previous"],
              counts["current"])
        if not private:
            assert len(rows) == 54745
            continue
        assert not counts["current"]
        for t in (0, 1):
            selected = [estimate(v) for v in rows if v[0] == t]
            print("bit", t, len(selected), "min", *map(min, zip(*selected)))
            if t:
                print("min b with L<0", min(b for b, _, lo, _, _ in selected if lo < 0))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check(Path(sys.argv[1]))
