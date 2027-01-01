"""問題13。五点の裸の成分では入口の語を増やし、一出口では型 P の三基底を使う。"""

from collections import Counter
from functools import cache
from itertools import permutations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_nine_both import FLAGS, GROUP, forward, groups, induced
from check_all_five import table, verify
from check_fan import CHILD, MISSING, minimal
from check_two_contacts import TOP, boards
from check_six import bits


def shapes(fixed):
    """入口を 0、指定された出口がある場合は 1 に置く。"""
    assert fixed in (1, 2)
    raw = [tuple(g[1 << i] for i in range(5)) for g in boards()]
    assert len(raw) == 232
    return sorted({min(induced(g, [*range(fixed), *rest])
                       for rest in permutations(range(fixed, 5))) for g in raw})


def moves(g):
    """五点の上下の語を指定して独立終点の最大駒数を求める。零は不採用。"""
    dual = {"D": "L", "U": "C", "C": "U", "L": "D"}

    def ordinary(s):
        for a in bits(s):
            adj = g[a.bit_length()-1]
            for b in bits(adj & s):
                for c in bits(adj & ~s):
                    yield s ^ a ^ b ^ c

    def event(s, a, letter):
        if letter == "C":
            if not (s & a):
                yield s | a
        elif s & a:
            if letter == "D":
                yield s ^ a
            else:
                assert letter in ("U", "L")
                other = s if letter == "U" else ~s
                for b in bits(g[a.bit_length()-1] & other):
                    yield s ^ a ^ b

    @cache
    def best(s, top, low):
        if not top and not low and all(not (s & g[a.bit_length()-1]) for a in bits(s)):
            return s.bit_count()
        result = 0
        for t in ordinary(s):
            result = max(result, best(t, top, low))
        if top:
            for t in event(s, 1, top[0]):
                result = max(result, best(t, top[1:], low))
        if low:
            for t in event(s, 2, dual[low[0]]):
                result = max(result, best(t, top, low[1:]))
        return result

    def solve(top, low=""):
        assert top in CHILD and (not low or low in GROUP)
        assert top[0] in "DU" and (not low or low[0] in "DU")
        # 満杯からの第一手は必ず入口の文字。
        return max((best(t, top[1:], low) for t in event(31, 1, top[0])), default=0)
    return solve


def bare_profiles():
    """D、U、UC の零の基底で扱えない盤だけ、全十九語を使う。"""
    assert TOP == ("D", "U", "UC") and len(CHILD) == 19
    cases = shapes(1)
    assert len(cases) == 19
    exceptions = []
    for g in cases:
        solve = moves(g)
        row = tuple(solve(word) for word in CHILD)
        assert max(row) == 2
        if any(row[CHILD.index(word)] < 2 for word in TOP):
            exceptions.append(row)
    profiles = minimal(exceptions)
    assert len(exceptions) == 3 and len(profiles) == 2
    return profiles


def add_five(code):
    """順方向の C++ ソースに、五点に由来する二つの型 P の基底を加える。"""
    at = "for (int value : {-2, 0, 2}) {"
    assert code.count(at) == 1
    extra = ['assert(W==20 && words[0]=="");']
    extra.extend(f'assert(words[{i}]=="{w}");' for i, w in enumerate(CHILD, 1))
    for row in bare_profiles():
        extra.append("{ Table prof; prof.fill(missing);")
        extra.extend(f"prof[{i}]={4*g-8};" for i, g in enumerate(row, 1) if g > 0)
        extra.append("clip(prof); put(P,prof); }")
    return code.replace(at, "\n".join(extra)+"\n"+at)


def closure(directory, name, code):
    """全生成の検査をそのまま実行し、外の子に使う単独の語の下界を型別に読む。"""
    at = "while (step(g)) ++g;"
    assert code.count(at) == 1
    extra = r"""
    for(int c : {E,D,A}) for(const auto& row : single[c].members) {
        cout << "branch " << (c == E ? "E" : c == D ? "D" : "A");
        for(int i=1; i<W; ++i) cout << ' ' << row.t[i];
        cout << '\n';
    }
"""
    cpp, exe = directory / f"{name}.cpp", directory / name
    cpp.write_text(code.replace(at, at+extra), encoding="utf-8")
    run(["c++", *FLAGS, str(cpp), "-o", str(exe)], check=True)
    output = run([str(exe)], text=True, capture_output=True, check=True).stdout
    rows = []
    for line in output.splitlines():
        if not line.startswith("branch "):
            print(name, line, flush=True)
            continue
        _, kind, *raw = line.split()
        row = tuple(map(int, raw))
        assert len(row) == 19 and all(v == MISSING or -8 <= v <= 4 for v in row)
        rows.append((kind, row))
    assert Counter(kind for kind, _ in rows) == {"E": 49, "D": 43, "A": 27}
    return sorted(rows)


def one_exit(lower):
    assert len(lower) == 25
    cases = shapes(2)
    assert len(cases) == 50
    counts = Counter()
    for g in cases:
        solve = moves(g)
        for row in lower:
            scores = []
            for top in TOP:
                scores.append(max(4*solve(top, w)-8+v
                                  for w, v in zip(GROUP, row, strict=True)
                                  if v != MISSING and solve(top, w) > 0))
            for d in (0, -2, 2):
                if all(a >= b for a, b in zip(scores, (d, -d, -d), strict=True)):
                    counts[d] += 1
                    break
            else:
                raise AssertionError((g, row, scores))
    assert counts == {0: 1229, -2: 8, 2: 13}
    print("one exit by basis 0,-2,2", counts[0], counts[-2], counts[2], flush=True)


def check_words(costs):
    """入口だけなら到達する集合で、一出口なら前巡の C++ 検査で独立に照合する。"""
    for g in shapes(1):
        adj = [{b for b in range(5) if row >> b & 1} for row in g]
        paths = [(a, b, c) for a, b, c in permutations(range(5), 3)
                 if b in adj[a] and c in adj[b]]

        def close(states):
            todo = list(states)
            while todo:
                s = todo.pop()
                for a, b, c in paths:
                    if a in s and b in s and c not in s:
                        t = (s - {a, b}) | {c}
                        if t not in states:
                            states.add(t)
                            todo.append(t)
            return states

        solve = moves(g)
        for word in CHILD:
            states = {frozenset(range(5))}
            for letter in word:
                if letter == "C":
                    step = {s | {0} for s in states if 0 not in s}
                elif letter == "D":
                    step = {s - {0} for s in states if 0 in s}
                elif letter == "U":
                    step = {s - {0, v} for s in states if 0 in s for v in adj[0] & s}
                else:
                    assert letter == "L"
                    step = {(s - {0}) | {v} for s in states if 0 in s for v in adj[0] - s}
                states = close(step)
            independent = (len(s) for s in states if all(not (adj[v] & s) for v in s))
            assert solve(word) == max(independent, default=0)

    tests = 0
    for i, graph in enumerate(boards()):
        solve = moves(tuple(graph[1 << v] for v in range(5)))
        for j, top in enumerate(TOP):
            for d, low in enumerate((*GROUP, "")):
                key = ((d*9+8)*9+8)*9+8
                expected = sum(row[key] >> (3*i+j) & 1 for row in costs)
                assert solve(top, low) == expected
                tests += 1
    assert tests == 232*3*9
    print("independent checks", 19*len(CHILD), tests, flush=True)


def main(directory):
    print("extra bases", *("".join(map(str, row)) for row in bare_profiles()), flush=True)
    code = forward()
    assert code.count("{P,E,P}") == 1
    code = code.replace("{P,E,P}", "{P,A,P},{P,E,P}")
    previous = closure(directory, "old", code)
    current = closure(directory, "new", add_five(code))
    assert current == previous
    print("unchanged branch rows", len(current), flush=True)
    lower = groups(minimal(row for kind, row in current if kind != "A"))
    one_exit(lower)
    costs = table(directory)
    check_words(costs)
    verify(lower, costs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    with TemporaryDirectory() as folder:
        main(Path(folder))
