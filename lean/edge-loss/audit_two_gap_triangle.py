"""Read the triangle table on stdin and compare to six-site jump projections."""
from itertools import permutations, product
import sys


def generate():
    words = ["", "S", "U", "SR", "UR", "SD", "UD", "URU", "SS", "URUR",
             "SRU", "SU", "US", "SUR", "URD", "URR", "URS"]
    # U--P--X--Z--D and triangle X,Y,Z. Only occupancy at X,Y
    # belongs to this calculation, the other sites are boundary conditions.
    edges = {"UP", "PX", "XY", "YZ", "XZ", "ZD"}
    edges |= {e[::-1] for e in edges}
    jumps = []
    for a, b, c in permutations("UPXYZD", 3):
        if a+b not in edges or b+c not in edges:
            continue
        if not set("XY").intersection((a, b, c)):
            continue
        if b == "Z" and {a, c} == {"X", "Y"}:
            continue
        letters = ["", ""]
        for k, e in enumerate((a+b, b+c)):
            for j, outward in enumerate(({"XP"}, {"ZX", "ZY"})):
                if e in outward:
                    letters[j] += "SU"[k]
                if e[::-1] in outward:
                    letters[j] += "DR"[k]
        jumps.append((a+b+c, *letters))
    todo = [(frozenset("XY"), frozenset(), "", "")]
    seen, scores = set(), {}
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        full, visited, top, bottom = state
        if top and len(visited) == 2:
            for hi, lo in product((None, "X"), (None, "X", "Y")):
                if hi is not None and hi == lo:
                    continue
                used = {hi, lo} & {"X", "Y"}
                if not used <= full:
                    continue
                key = (words.index(top)+17*(hi == "X"),
                       words.index(bottom)+17*(lo is not None))
                value = -2*(len(full)-(lo is not None))
                scores[key] = max(scores.get(key, -1000), value)
        for jump, a, b in jumps:
            if top+a not in words or bottom+b not in words:
                continue
            if any((x in full) != (i < 2)
                   for i, x in enumerate(jump) if x in "XY"):
                continue
            new = full.symmetric_difference(set(jump) & {"X", "Y"})
            todo.append((new, visited.union({"X", "Y"} - new), top+a, bottom+b))
    return scores


def main():
    records = [tuple(map(int, line.split())) for line in sys.stdin]
    expected = generate()
    assert len(records) == len(expected)
    assert set(records) == {(a, b, s) for (a, b), s in expected.items()}
    print("matching records", len(records))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
