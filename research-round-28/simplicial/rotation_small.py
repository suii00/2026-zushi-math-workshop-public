"""Check sample binary subsets without moving symbolic labels."""
from itertools import combinations
from moving import direct


def compare(l, out):
    b, w = 3*l, 4*l
    m = l//2-1
    values = list(range(2*l+1, b-1, 2))
    assert len(values) == m
    chosen = [set(), set(values)]
    for size in (1, 2):
        chosen.extend(set(c) for c in combinations(values, size))
    chosen.extend(set(values[skip::mod]) for mod in range(2, 8) for skip in range(mod))
    chosen = {frozenset(c) for c in chosen}
    wrong = 0
    for base in range(0, 3*w, w):
        ban = []
        for r in range(w):
            ban.append({i ^ r for i in range(b+1)}
                       | {b ^ j for j in range(r+1)}
                       | {r+out[i][base+r] for i in range(b)})
        for x in chosen:
            holes = set(x) | {b-1}
            for r, bad in enumerate(ban):
                holes.add(r+b+1)
                holes.remove(min(holes-bad))
            actual = {v-w for v in holes if v>w}
            rotated = {values[j-3] for j, v in enumerate(values) if v in x}
            if actual != rotated | {b-1}:
                wrong += 1
    assert (wrong == 0) == (l != 16)
    print("l subsets phases failures", l, len(chosen), 3, wrong)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    _, table = direct()
    for scale in (16, 32, 64):
        compare(scale, table)
