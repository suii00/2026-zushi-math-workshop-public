"""Join.md の AddPair による比の改善。比較は全て整数だけで行う。"""

from collections import Counter


def above(x, y):
    """x > (1+sqrt(2))y かどうか。"""
    return x > y and (x-y)**2 > 2*y*y


def fits(x, y):
    return not above(x, y) and not above(y, x)


def action(a, b, c):
    assert fits(a, b) and not above(b, c) and not above(c, a+b)
    if not above(a+b, c):
        return 1
    if not above(b+c, a):
        return 2
    return 3


def local():
    total = Counter()
    for a in range(1, 65):
        for b in range(1, 65):
            if not fits(a, b):
                continue
            for c in range(1, 65):
                if above(b, c) or above(c, a+b):
                    continue
                case = action(a, b, c)
                total[case] += 1
                if case == 1:
                    assert fits(a+b, c)
                elif case == 2:
                    assert fits(b, c) and fits(a, b+c)
                else:
                    assert b >= 2 and 2*max(a, c)**2 < b*b
                    for u in range(1, b):
                        v = b-u
                        if fits(u, v):
                            assert fits(a, u) and fits(v, c) and fits(a+u, v+c)
                            total[4] += 1
    print("local", *(total[i] for i in range(1, 5)))


class Converted:
    def __init__(self):
        self.length = []
        self.rules = []
        self.cases = Counter()

    def letter(self, x):
        self.rules.append((x,))
        self.length.append(1)
        return len(self.rules)-1

    def append(self, left, right):
        length = self.length
        flipped = length[left] > length[right]

        def split(name):
            a, b = self.rules[name]
            return (b, a) if flipped else (a, b)

        def make(a, b):
            assert fits(length[a], length[b])
            self.rules.append((b, a) if flipped else (a, b))
            self.length.append(length[a]+length[b])
            return len(self.rules)-1

        x, y = (right, left) if flipped else (left, right)
        assert length[x] <= length[y] <= 8*length[x]
        pending = []
        while above(length[y], length[x]):
            y, c = split(y)
            pending.append(c)
        assert len(pending) <= 4
        z = make(x, y)
        while pending:
            c = pending.pop()
            a, b = split(z)
            case = action(length[a], length[b], length[c])
            self.cases[case] += 1
            if case == 1:
                z = make(z, c)
            elif case == 2:
                z = make(a, make(b, c))
            else:
                u, v = split(b)
                z = make(make(a, u), make(v, c))
        return z

    def recheck(self):
        words = []
        for i, rule in enumerate(self.rules):
            if len(rule) == 1:
                words.append(bytes(rule))
            else:
                a, b = rule
                assert 0 <= a < i and 0 <= b < i
                x, y = len(words[a]), len(words[b])
                assert (x-y)**2 <= 2*min(x, y)**2
                words.append(words[a]+words[b])
            assert len(words[-1]) == self.length[i]
        return words


def convert(rules):
    g = Converted()
    before, refs, maximum = [], [], 0
    for rule in rules:
        used = len(g.rules)
        if len(rule) == 1:
            before.append(bytes(rule))
            refs.append(g.letter(rule[0]))
        else:
            a, b = rule
            before.append(before[a]+before[b])
            refs.append(g.append(refs[a], refs[b]))
        increase = len(g.rules)-used
        assert 1 <= increase <= 13
        maximum = max(maximum, increase)
    after = g.recheck()
    assert [after[i] for i in refs] == before
    return maximum, g.cases


def inputs(size, style):
    """異なる二つの形の木を、左右全ての許された長さで連結する。"""
    rules = []
    root = {}
    for k in range(2):
        root[1, k] = len(rules)
        rules.append((k,))
    for n in range(2, size+1):
        for k in range(2):
            a = (n+8)//9 if style < 3 else n//2
            if (style == 1) or (style == 2 and (k+n) % 2):
                a = n-a
            root[n, k] = len(rules)
            rules.append((root[a, k], root[n-a, 1-k]))
    for x in range(1, size+1):
        for y in range(1, size+1):
            if max(x, y) <= 8*min(x, y):
                rules.append((root[x, 0], root[y, 1]))
    return rules


def main():
    assert __debug__
    local()
    counts = Counter()
    maximum = 0
    number = 0
    for style in range(4):
        rules = inputs(96, style)
        number += len(rules)
        used, branches = convert(rules)
        counts.update(branches)
        maximum = max(maximum, used)
    print("rules", number, *(counts[i] for i in range(1, 4)), maximum)
    assert min(counts[i] for i in range(1, 4)) > 0


if __name__ == "__main__":
    main()
