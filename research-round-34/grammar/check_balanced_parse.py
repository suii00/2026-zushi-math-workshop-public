"""BalancedParse.md の分割の意味を直接検査する有限例。"""

from collections import Counter, defaultdict
from dataclasses import dataclass, field
from itertools import groupby, product

from check_order import choose, realized, windows


def ranks(row, s, fixed):
    """区切りは -1。固定順、または短い列に三乗の重みを使う順位を返す。"""
    names = sorted(set(row) - {-1})
    ids = {x: i for i, x in enumerate(names)}
    if fixed or not s:
        return ({x: i if fixed != -1 else -i for x, i in ids.items()}, 0, 0)
    pos = [ids.get(x, -1) for x in row]
    L = 8*(1 + (s-1).bit_length())
    events = []
    for seq, freq in windows(pos, len(ids), 2*L):
        m = len(seq)
        q = m//2 + 1
        for test in (seq[:q], seq[-q:][::-1]):
            if len(set(test)) == q:
                events.append((test, m**3 + (2*s*freq if m == L else 0)))
    bits = choose(events, len(ids), L+1, False)
    return ({x: (bits[i], i) for x, i in ids.items()}, L, realized(events, bits))


@dataclass
class Group:
    kind: str
    base: int
    units: tuple
    direct: bool
    fragments: list = field(default_factory=list)


@dataclass
class Pause:
    source: Group
    left: int
    right: int
    length: int

    def remaining(self):
        return self.source.units[self.left:self.right]


def context_ids(word, radius):
    """長さ 2*radius+1 の同じ窓に同じ番号。比較は完全一致で行う。"""
    ids = list(word)
    k = 1
    size = 2*radius+1
    while k < size:
        step = min(k, size-k)
        table = {}
        ids = [table.setdefault((x, y), len(table)) for x, y in zip(ids, ids[step:])]
        k += step
    return ids


class Parser:
    def __init__(self, text, C, fixed=0, radius=64):
        self.text = text
        self.C = C
        self.fixed = fixed
        self.radius = radius
        self.stats = Counter()
        self.word = []
        self.key = {}
        self.rule = []
        self.sources = []
        self.runs = defaultdict(int)
        self.classes = {}
        for x in sorted(set(text)):
            self.normal(("letter", x), (x,))
        self.row = [self.key["letter", x] for x in text]
        self.H = 1

    def normal(self, key, word):
        if key not in self.key:
            self.key[key] = len(self.word)
            self.word.append(word)
            self.rule.append(key)
        name = self.key[key]
        assert self.word[name] == word and word
        return name

    def size(self, item):
        return item.length if isinstance(item, Pause) else len(self.word[item])

    def join(self, left, right):
        x, y = self.size(left), self.size(right)
        assert 1 <= min(x, y) and max(x, y) <= 8*min(x, y)
        self.stats["joins"] += 1
        return self.normal(("join", self.H, left, right), self.word[left]+self.word[right])

    def chunk(self, pause, start, end, role):
        group = pause.source
        assert pause.left <= start < end <= pause.right
        seq = group.units[start:end]
        # 同じ局所記述なら、元の塊の位置と全長が違っても同じ記号。
        name = self.normal((role, self.H, group.kind, group.base, seq),
                           tuple(c for x in seq for c in self.word[x]))
        group.fragments.append((start, end, name))
        self.stats[role+group.kind] += 1
        return name

    def grouped(self, kind, seq, direct):
        assert len(seq) >= 2
        assert all(self.H <= self.size(x) < 2*self.H for x in seq)
        source = Group(kind, self.H, tuple(seq), direct)
        self.sources.append(source)
        p = Pause(source, 0, len(seq), sum(self.size(x) for x in seq))
        if p.length <= 6*self.H:
            return self.chunk(p, 0, len(seq), "now")
        return p

    def peel(self, pause, front):
        h = pause.source.base
        count = self.H//h
        if front:
            a, b = pause.left, pause.left+count
        else:
            a, b = pause.right-count, pause.right
        out = self.chunk(pause, a, b, "peel")
        if front:
            pause.left = b
        else:
            pause.right = a
        pause.length -= self.size(out)
        assert self.H <= self.size(out) < 2*self.H
        assert pause.length > 2*self.H and pause.left < pause.right
        self.stats["later"] += int(h < self.H)
        return out

    def audit_row(self):
        labels = []
        copy = []
        for item in self.row:
            if isinstance(item, Pause):
                src = item.source
                assert item.length > 6*self.H
                assert item.length == sum(self.size(x) for x in item.remaining())
                for i in range(item.left, item.right):
                    name = src.units[i]
                    for j, c in enumerate(self.word[name]):
                        copy.append(c)
                        labels.append((src.kind, src.base, name, j,
                                       i == item.left and j == 0,
                                       i+1 == item.right and j+1 == self.size(name)))
            else:
                assert self.H <= self.size(item) <= 6*self.H
                for j, c in enumerate(self.word[item]):
                    copy.append(c)
                    labels.append(("regular", item, j))
        assert tuple(copy) == self.text
        r = self.radius*self.H
        if 2*r < len(copy) and self.H > 1:
            seen = {}
            for i, key in enumerate(context_ids(self.text, r), r):
                if key in seen:
                    self.stats["equal"] += 1
                    self.stats["pause_equal"] += int(labels[i][0] != "regular")
                assert seen.setdefault(key, labels[i]) == labels[i]

    def check_class(self, x, k):
        """実測可能な長さでは、回転・短い周期の両方を直接調べる。"""
        if k < 2*self.radius+4:
            return
        letters = self.word[x]
        shifts = [letters[i:]+letters[:i] for i in range(len(letters))]
        assert len(set(shifts)) == len(letters)
        key = min(shifts)
        assert self.classes.setdefault(key, (self.H, x)) == (self.H, x)
        self.stats["longrun"] += 1

    def stage(self):
        H = self.H
        assert all(self.size(x) >= H for x in self.row)
        # 既存の保留区間は識別番号を参照せず全て区切りにする。
        target = [x if self.size(x) < 2*H else -1 for x in self.row]
        row = []
        seq = []
        i = 0
        for name, run in groupby(target):
            length = len(list(run))
            if name < 0:
                row.extend(self.row[i:i+length])
                seq.extend([-1]*length)
            elif length == 1:
                row.append(name)
                seq.append(name)
            else:
                self.runs[name] = max(length, self.runs[name])
                self.check_class(name, length)
                row.append(self.grouped("R", (name,)*length, False))
                seq.append(-1)
            i += length
        assert all(x != y or x == -1 for x, y in zip(seq, seq[1:]))
        n = len(self.text)
        s = (n+H*self.C-1)//(H*self.C) if H*self.C <= n else 0
        rank, limit, potential = ranks(seq, s, self.fixed)
        grouped = []
        i = 0
        short = set()
        long_cost = 0
        for active, entries in groupby(seq, lambda x: x >= 0):
            sub = tuple(entries)
            if not active:
                grouped.extend(row[i:i+len(sub)])
            else:
                order = [rank[x] for x in sub]
                cuts = [0]+[j+1 for j in range(1, len(sub)-1)
                            if order[j-1] > order[j] < order[j+1]]+[len(sub)]
                for a, b in zip(cuts, cuts[1:]):
                    block = sub[a:b]
                    if len(block) == 1:
                        grouped.append(block[0])
                    else:
                        direct = len(block) > 2*limit
                        if direct:
                            long_cost += len(block)
                        else:
                            short.add(block)
                        grouped.append(self.grouped("J", block, direct))
            i += len(sub)
        if limit:
            assert sum(len(t)**3 for t in short) + s*long_cost <= potential
        lone = [self.size(x) < 2*H for x in grouped]
        assert not any(a and b for a, b in zip(lone, lone[1:]))
        out = []
        for i, item in enumerate(grouped):
            if lone[i]:
                continue
            left = i == 1 and lone[0]
            right = i+1 < len(grouped) and lone[i+1]
            if isinstance(item, Pause):
                assert item.length > 6*H
                self.stats["both"+item.source.kind] += int(left and right)
                if left:
                    out.append(self.join(grouped[0], self.peel(item, True)))
                suffix = self.peel(item, False) if right else None
                if item.length <= 12*H:
                    out.append(self.chunk(item, item.left, item.right, "release"))
                else:
                    out.append(item)
                if right:
                    out.append(self.join(suffix, grouped[i+1]))
            else:
                assert 2*H <= self.size(item) <= 6*H
                if left:
                    item = self.join(grouped[0], item)
                if right:
                    item = self.join(item, grouped[i+1])
                out.append(item)
        assert out
        self.row = out
        self.H *= 2

    def parse(self):
        while True:
            self.audit_row()
            if len(self.row) == 1 and isinstance(self.row[0], int):
                break
            self.stage()
        # 各保留区間の元の単位が、左端・右端・残りに一度ずつ入る。
        for block in self.sources:
            i = 0
            for start, end, name in sorted(block.fragments):
                assert start == i and end > start
                assert self.word[name] == tuple(c for x in block.units[start:end] for c in self.word[x])
                i = end
            assert i == len(block.units)
        assert self.word[self.row[0]] == self.text
        return self.row[0]


def complexity(x):
    return max([2]+[(len({x[i:i+h] for i in range(len(x)-h+1)})+h-1)//h
                    for h in range(1, len(x)+1)])


def examples():
    yield (2,)+(1,)*4096+(3,), 3, 0
    yield (0,)*2+(1,)*8192+(0,)*3, 5, 0
    yield ((2,)+(1,)*4096+(3,)+(1,)*6000)*2, 6, 0
    yield (0, 1, 0, 1)*1024+(2,)+(1, 0, 1, 0)*1100, 8, 0
    yield tuple(range(90))+(90,)*2+(91,), 93, 1
    yield (67,)*2+tuple(range(67))+(68,)*3, 69, 1
    yield (48, 49)+(52,)*2+tuple(range(48))+(53,)*2+(50, 51), 54, 1
    yield (2,)*2+tuple(range(3, 6003))+(1,)*2, 6002, 1
    yield tuple(range(96))*25, 96, 0


def main():
    assert __debug__
    total = Counter()
    for limit, symbols in ((10, 2), (7, 3)):
        for n in range(2, limit+1):
            for x in product(range(symbols), repeat=n):
                C = complexity(x)
                for fixed in (0, 1, -1):
                    p = Parser(x, C, fixed)
                    p.parse()
                    total.update(p.stats)
                    total["cases"] += 1
    print("exhaustive", *(total[k] for k in ("cases", "joins", "nowR", "nowJ")))
    extra = Counter()
    for w, C, fixed in examples():
        p = Parser(w, C, fixed)
        p.parse()
        extra.update(p.stats)
        extra["cases"] += 1
    keys = ("cases", "longrun", "peelR", "peelJ", "bothR", "bothJ", "later", "equal", "pause_equal")
    print("special", *(extra[k] for k in keys))
    assert all(extra[k] > 0 for k in keys)


if __name__ == "__main__":
    main()
