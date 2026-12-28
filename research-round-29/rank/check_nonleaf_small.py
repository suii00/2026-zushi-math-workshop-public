"""Verify the exterior credits by peg balances and play complete small boards."""
from collections import Counter, deque
from itertools import permutations
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_move_to_leaf import numbers
from check_rank_four_all_small import examples
from check_rank_three_small import WORDS


def credits(count, leaves):
    # b is the only vertex shared with the unknown interior.
    edges = ["xp", "py", "yb", "bz"] + (["bw"] if count == 3 else [])
    edges += ["p"+i for i in "rs"[:leaves]]
    full = frozenset("".join(edges))
    adj = {v: set() for v in full}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    # We maximize minus lambda at x. Ordinary jumps leave this score unchanged.
    moves = [("", "x", -1), ("x", "", 0), ("x", "p", -1), ("xp", "", 1)]
    for v in full:
        moves.extend((a+v, c, 0) for a, c in permutations(adj[v], 2))
    moves = [(set(u), set(v), r) for u, v, r in moves]

    def close(states):
        todo = deque(states)
        while todo:
            s = todo.popleft()
            for u, v, r in moves:
                if u <= s and not v & s:
                    t = s-u | v
                    if states[s]+r > states.get(t, -1000):
                        states[t] = states[s]+r
                        todo.append(t)
        return states

    def inner(states, before, after):
        # Allow the prescribed interior jumps at this exact state of b.
        return close({(s-{"b"} | ({"b"} if after else set())): val
                      for s, val in states.items() if ("b" in s) == before})

    def solve(word, occupied):
        states, before = close({full: 0}), True
        for letter in word:
            states = inner(states, before, letter != "C")
            step = {}
            for s, val in states.items():
                if ("b" in s) != (letter != "C"):
                    continue
                if letter in "DC":
                    candidates = [s-u | v for u, v, r in moves
                                  if "b" in u | v and u <= s and not v & s]
                else:
                    candidates = [s ^ {"b", a} for a in adj["b"] if (a in s) == (letter == "L")]
                for t in candidates:
                    step[t] = max(step.get(t, -1000), val)
            before = letter == "C"
            states = close(step)
        best = -1000
        for s, val in inner(states, before, occupied).items():
            if ("b" in s and not occupied) or any(set(uv) <= s for uv in edges):
                continue
            sources = s & set("yzw")
            repair = {0: 0, 1: 2, 2: 2, 3: 4}[len(sources)]
            if sources == {"z", "w"}:
                repair = 3
            # |s| still counts b. The interior endpoint already counted it once.
            best = max(best, val+len(s)-occupied-repair)
        assert best > -1000
        return len(full)-1+5*(best-1-leaves)

    for word in WORDS:
        free, held = solve(word, False), solve(word, True)
        yield min(free, held)
        yield free


def compare():
    source = Path(__file__).with_name("check_nonleaf.cpp").read_text()
    for count, name in [(2, "two"), (3, "three")]:
        data = source.split("Credits "+name+"[3]={")[1].split("};")[0]
        for k, row in enumerate(re.findall(r"\{([^}]+)\}", data)):
            values = list(map(int, row.split(",")))
            actual = list(credits(count, k))
            assert values == actual, (count, k, values, actual)
            print("credits", count, k, len(actual), min(actual), max(actual))
        assert k == 2


def games():
    totals = Counter()
    drops = Counter()
    for n, graph in examples(7):
        sets = [s for s in range(1 << n)
                if all(not (s >> i & s >> j & 1) for i, j in graph)]
        alpha = max(s.bit_count() for s in sets)
        mandatory = [i for i in range(n)
                     if all(s >> i & 1 for s in sets if s.bit_count() == alpha)]
        for b, c in permutations(mandatory, 2):
            if sum(b in e for e in graph) < 2:
                continue
            mask = (1 << b) | (1 << c)
            drop = alpha-max(s.bit_count() for s in sets if not s & mask)
            drops[drop] += 1
            y, p, x = range(n, n+3)
            for k in range(3):
                g = graph+[(y, b), (y, c), (y, p), (p, x)]+[(p, x+1+i) for i in range(k)]
                order = n+3+k
                a, m, d = numbers(order, g, x)
                assert a == alpha+1+k and d == m+a-order and 5*d <= order
                totals[n] += 1
    print("drops", sorted(drops.items()), "games", sorted(totals.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    compare()
    games()
