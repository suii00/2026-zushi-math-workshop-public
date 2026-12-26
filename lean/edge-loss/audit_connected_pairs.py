"""Compare --core to projections of actual length-two walks. Check both fork plays."""
from itertools import permutations
import sys


def jumps(edges):
    edges = set(edges)
    edges |= {e[::-1] for e in edges}
    sites = sorted(set("".join(edges)))
    return {a+b+c for a, b, c in permutations(sites, 3)
            if a+b in edges and b+c in edges}


def project(jump, cuts):
    outputs = []
    for outward in cuts:
        w = ""
        for k in range(2):
            e = jump[k:k+2]
            if e in outward:
                w += "SU"[k]
            if e[::-1] in outward:
                w += "DR"[k]
        outputs.append(w)
    return outputs


def play(occupied, sites, jump):
    if any((p in occupied) != (i < 2) for i, p in enumerate(jump) if p in sites):
        return None
    return occupied.symmetric_difference(set(jump) & sites)


def core():
    words = ["", "S", "U", "SR", "UR", "SD", "UD", "URU", "SS", "URUR",
             "SRU", "SU", "US", "SUR", "URD", "URR", "URS"]
    steps = {}
    for j in jumps(["rs", "zr", "zs", "xr", "us", "za", "xy", "uv"]):
        if not set(j).intersection("rs") or j in {"rzs", "szr"}:
            continue
        steps[j] = project(j, [{"zr", "zs"}, {"xr"}, {"us"}])
    sites = set("rs")
    todo = [(frozenset(q), frozenset(sites-set(q)), ("", "", ""))
            for q in ("r", "s", "")]
    seen, best = set(), {}
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        full, visited, scripts = state
        if visited == sites:
            for paid in [None, *full]:
                a, b, c = map(words.index, scripts)
                key = (a+17*(paid is not None), b, c)
                score = -2*len(full-{paid})
                best[key] = max(best.get(key, -10), score)
        for move, letters in steps.items():
            after = play(full, sites, move)
            if after is None:
                continue
            result = tuple(x+y for x, y in zip(scripts, letters))
            if all(t in words for t in result):
                todo.append((after, visited.union(sites-after), result))
    return best


def fork():
    sites = set("rsxyuv")
    legal = jumps(["rs", "rx", "xy", "ru", "uv", "as", "by", "cv", "db", "ec"])
    for initial, script, want in [
            ("s", "xrs asr byx xrs vur sru ecv uvc", ["S", "S", "UR"]),
            ("r", "yxr urx asr cvu dby xyb urx dby xyb", ["S", "URUR", "S"])]:
        full = sites-{initial}
        words = ["", "", ""]
        for j in script.split():
            assert j in legal
            full = play(full, sites, j)
            assert full is not None
            letters = project(j, [{"as"}, {"by"}, {"cv"}])
            words = [a+b for a, b in zip(words, letters)]
        assert words == want and not full


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    found = [tuple(map(int, line.split())) for line in sys.stdin]
    expected = core()
    assert len(found) == len(expected)
    assert set(found) == {(*w, s) for w, s in expected.items()}
    fork()
    print("matching records", len(found), "explicit plays", 2)
