"""二十三点の生成式を別に数え、追加辺の全選択とすべての操作列を調べる。"""

from collections import Counter
from itertools import combinations, pairwise
from pathlib import Path
import sys


# Exponents of vertices, outside pairs, chord trees and special edges.
def mul(a, b):
    result = Counter()
    for (n, p, r, t), x in a.items():
        for (m, q, s, u), y in b.items():
            if n+m <= 23 and p+q <= 9 and r+s <= 1 and t+u <= 1:
                result[n+m, p+q, r+s, t+u] += x*y
    return result


def stars(a):
    term = result = Counter({(1, 0, 0, 0): 1})
    while term:
        term = mul(term, a)
        result += term
    return result


def expressions():
    pair = Counter({(0, 1, 0, 0): 1})
    finish = Counter({(0, 0, 1, 0): 1})
    bridge = Counter({(0, 0, 0, 1): 1})
    s = h = y = z = p = u = v = Counter()
    for _ in range(27):
        f = mul(finish, h+z) + p + v
        q = stars(s+f+y)
        x = stars(s+mul(finish, h)+p)
        new = (mul(pair, mul(stars(s), stars(s+s+f))), q-stars(s+f),
               mul(x, q), mul(y, q), mul(q, mul(bridge, q)+u), mul(x, p), mul(u, q))
        if (s, h, y, z, p, u, v) == new:
            return s+s+f
        s, h, y, z, p, u, v = new
    raise AssertionError("級数が安定しない")


def vertices(mask):
    assert 0 <= mask < 2**23
    return {i for i in range(23) if (mask >> i) & 1}


class Tree:
    def __init__(self, word, h):
        assert len(word) == 67
        labels = []
        edges = {}
        stack = []
        for k, c in enumerate(word):
            if c == ")":
                assert len(stack) > 1
                stack.pop()
            elif c in "01234":
                assert stack and word[k+1] in "bwjx"
            else:
                assert c in "bwjx"
                j = len(labels)
                if j:
                    assert word[k-1] in "01234"
                    edges[stack[-1], j] = int(word[k-1])
                labels.append(c)
                stack.append(j)
        assert stack == [0] and len(labels) == 23
        self.edges = set(edges)
        self.pairs = [e for e in edges if edges[e] == 1]
        self.black = {i for i, c in enumerate(labels) if c == "j"}
        self.x = {i for i, c in enumerate(labels) if c == "x"}
        self.white = self.x | {i for i, c in enumerate(labels) if c == "w"}
        assert len(self.x) == 10-h and len(self.black) == 13-h
        assert len(self.pairs) == h and len({i for e in self.pairs for i in e}) == 2*h
        assert all({labels[i], labels[j]} == {"b", "w"} for i, j in self.pairs)
        assert all(i not in self.white or j not in self.white for i, j in edges)
        a, = [e for e in edges if edges[e] == 4]
        assert set(a) <= self.black
        self.partners = {i: set() for i in self.x}
        for i, j in edges:
            if edges[i, j] == 2:
                assert {labels[i], labels[j]} == {"x", "j"}
                if j in self.x:
                    i, j = j, i
                self.partners[i].add(j)
        assert all(len(v) == 2 for v in self.partners.values())
        parts = [{i} for i in self.black]
        for v in self.partners.values():
            left, right = [z for z in parts if z & v]
            parts.remove(left)
            parts.remove(right)
            parts.append(left | right)
        assert len(parts) == 3
        chord, = [z for z in parts if not z & set(a)]
        assert len(chord) >= 2
        self.chords = list(combinations(sorted(chord), 2))
        assert not self.edges.intersection(self.chords)

    def win(self, line, edges):
        kind, bonus, *path = line.split()
        bonus = int(bonus)
        assert kind == "win" and bonus in (0, 1) and 1 <= len(path) <= 23
        moves = [vertices(int(t)) for t in path]
        missing = set(range(23)) - moves[0]
        if bonus:
            assert len(missing) == 2 and 0 in missing and tuple(sorted(missing)) in edges
        else:
            a, = missing
            assert a == 0 or (0, a) in edges
        for before, after in pairwise(moves):
            i, j = sorted(before - after)
            k, = after - before
            assert (i, j) in edges
            assert any(tuple(sorted((x, k))) in edges for x in (i, j))
        end = moves[-1]
        assert all(not set(pair) <= end for pair in self.pairs)
        slack = len(end & self.white) + bonus - 5

        def match(left, free):
            if not left:
                return len(free & end) <= slack
            x = min(left)
            return any(match(left-{x}, free-{j}) for j in self.partners[x] & free
                       if x not in end or j not in end)

        assert match(self.x, self.black)

    def verify(self, lines, stats):
        for edge in self.chords:
            base = self.edges | {edge}
            line = next(lines)
            stats["boards"] += 1
            if line.startswith("split "):
                extra = vertices(int(line.split()[1]))
                assert extra <= self.x | self.black and len(extra) == len(self.x)+1
                assert not any(set(e) <= extra for e in base)
                stats["mixed" if extra & self.x else "black"] += 1
                for e in combinations(sorted(extra), 2):
                    if set(e) <= self.x:
                        continue
                    stats["extra"] += 1
                    self.win(next(lines), base | {e})
            else:
                self.win(line, base)


def check(generation, replay):
    data = generation.read_text().splitlines()
    lines = iter(replay.read_text().splitlines())
    stats = {h: Counter() for h in range(3, 10)}
    assert 0 < len(data)-8 <= 100000 and len(set(data[:-8])) == len(data)-8
    for item in data[:-8]:
        p, word = item.split()
        h = int(p)
        stats[h]["opened"] += 1
        Tree(word, h).verify(lines, stats[h])
    label, size, trees, goal, total, history = data[-8].split()
    assert (label, size, trees, goal) == ("pair", "23", "1", "5")
    assert int(total) > int(history) > 0
    assert next(lines) == f"23 {len(data)-8}"
    ways = expressions()
    keys = ("ways", "low", "opened", "boards", "black", "mixed", "extra", "visits")
    for h, row in stats.items():
        i, root, number, low, unresolved, opened = map(int, data[h-10].split())
        j, seen, boards, visits = map(int, next(lines).split())
        assert i == h == j and ways[23, h, 1, 1] == number
        assert 0 <= low <= root <= number and root > 0
        assert row["opened"] == opened == seen <= unresolved <= number
        assert opened <= boards == row["boards"] <= visits
        row.update(ways=number, low=low, visits=visits)
        print(h, *(row[key] for key in keys))
    assert next(lines) == "verified" and not list(lines)
    print("total", *(sum(row[key] for row in stats.values()) for key in keys))


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit("python3.12 -B count_pair.py generation.txt replay.txt")
    check(Path(sys.argv[1]), Path(sys.argv[2]))
