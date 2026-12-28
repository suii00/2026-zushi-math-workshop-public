"""CombStem.md. Explicit play, without a shortest path or a greedy oracle."""
from collections import Counter
from random import Random

from check_comb_plays import Star
from check_comb_stars import price
from check_comb_stem import fib, formula


class Play:
    def __init__(self, arms, k, ordinary):
        self.star = star = Star(arms)
        self.remaining = sorted(range(len(arms)), key=lambda i: star.sizes[i])
        self.path = [0]+list(range(star.n, star.n+k))
        self.edges = set(star.e+list(zip(self.path, self.path[1:])))
        self.edges |= {(j, i) for i, j in self.edges}
        self.s = set(range(k+star.n))
        self.paid = 0
        self.ordinary = ordinary
        self.q = self.path[-1]

    def jump(self, i, j, k):
        assert (i, j) in self.edges and (j, k) in self.edges
        assert i in self.s and j in self.s and k not in self.s
        self.s.difference_update([i, j])
        self.s.add(k)
        self.paid += 1

    def root(self, action):
        i = self.q
        assert not self.ordinary or (action == "D" and not self.paid)
        if action == "C":
            assert i not in self.s
            self.s.add(i)
            return
        assert i in self.s
        self.s.remove(i)
        self.paid += 1
        if action != "D":
            v = self.path[-2]
            assert (action == "U") == (v in self.s)
            self.s.symmetric_difference_update({v})

    def prepare(self, i):
        # Fill empty path position i from the right.
        a = self.path
        if a[i] in self.s:
            return
        if i == len(a)-1:
            self.root("C")
            return
        self.prepare(i+1)
        if i == len(a)-2:
            self.root("L")
        else:
            self.prepare(i+2)
            self.jump(a[i+2], a[i+1], a[i])

    def create(self):
        a = self.path
        self.prepare(1)
        if len(a) == 2:
            self.root("L")
        else:
            self.prepare(2)
            self.jump(a[2], a[1], 0)

    def cheap(self, i):
        c, m = self.star.parts[i]
        for l in range(1, len(m)):
            self.jump(m[l], c[l], m[l-1])

    def use(self, dest):
        i = self.remaining.pop()
        self.jump(self.star.parts[i][1][0], 0, dest)
        self.cheap(i)

    def pair(self):
        i = self.remaining.pop()
        c, m = self.star.parts[i]
        self.jump(c[1], m[0], 0)
        self.use(m[0])
        self.create()
        self.jump(0, m[0], c[1])
        self.cheap(i)

    def groups(self, add=False, odd_two=False):
        # If add is set, insert one U,C after the first A of a group.
        left = self.remaining
        n = len(left)-add
        if not n:
            return
        r = min(range((n+3)//4, (n+2)//3+1),
                key=lambda b: sum(self.star.sizes[i] for i in left[:b])+max(0, n-3*b))
        for z in range(r):
            i = left.pop(0)
            c, m = self.star.parts[i]
            cnt = 3+(z < n-3*r)-(z < 3*r-n) if n > 1 else 1
            if cnt == 4:
                u = left.pop()
                x, b = self.star.parts[u]
                self.jump(x[1], b[0], 0)
                self.use(b[0])
            self.jump(c[1], m[0], 0)
            if add:
                self.use(self.path[1])
                self.create()
                add = False
            if odd_two:
                self.jump(self.path[1], 0, m[0])
            if cnt >= 2:
                self.use(m[0])
            if cnt >= 3:
                self.jump(c[2], m[1], c[1])
                self.jump(c[1], m[0], 0)
                if cnt == 3:
                    self.use(m[0])
                else:
                    self.jump(0, b[0], x[1])
                    self.cheap(u)
            start = 2 if cnt >= 3 else 1
            for l in range(start, len(m)):
                self.jump(c[l+1], m[l], c[l])
            for l in range(start, len(m)):
                self.jump(c[l]+1, c[l], m[l])

    def run(self, arms):
        p = len(arms)
        k = len(self.path)-1
        s, e = divmod(k, 2)
        t = s+e
        sizes = sorted(self.star.sizes)
        h, h1 = price(sizes), price(sizes[:-1])
        d = not e if self.ordinary else p == 2 and s+1+h < 2*t
        assert k >= 1
        if self.ordinary or d == (not e):
            self.root("D")
            j = k
        else:
            self.root("U")
            j = k-1
        while j >= 2:
            self.jump(*self.path[j-2:j+1])
            j -= 2
        if d:
            add = self.ordinary and k and p > 1 and h > 1+h1
            self.groups(add=bool(add))
            typ = "DUC" if add else "D"
        else:
            choices = [] if p == 2 else [(t+h1, 1)]
            if not self.ordinary:
                for b in range(p//4+1):
                    a = p-4*b
                    if a >= 2:
                        choices.append((sum(sizes[:b])+b+2*t+(a > 2)+max(0, a-3)*fib(k), a))
            a = min(choices)[1] if choices else 1
            for u in range(a-2 if a >= 3 else a):
                if u:
                    self.create()
                self.use(self.path[1])
            if a >= 3:
                self.pair()
            self.groups(odd_two=p == 2 and self.ordinary)
            typ = ("U" if a == 1 else "UCU" if a == 2 else
                   "pair" if a == 3 else "repeat")
        assert not self.remaining
        assert not any(i in self.s and j in self.s for i, j in self.edges)
        wanted = formula(arms, k)[not self.ordinary]
        assert self.paid == wanted, (sizes, k, self.ordinary, self.paid, wanted)
        return typ


def main():
    rng = Random(5123)
    count = Counter()
    n = largest = total = 0
    for p in range(1, 22):
        for k in range(1, 15):
            for m in (1, 3, 9, 21, 37):
                arms = [[rng.randint(1, 3) for _ in range(rng.randint(max(1, m-3), m))]
                        for _ in range(p)]
                for ordinary in (True, False):
                    a = Play(arms, k, ordinary)
                    largest = max(largest, len(a.s))
                    count[a.run(arms)] += 1
                    n += 1
                    total += a.paid
    print("replay", n, largest, total, sorted(count.items()))
    for j in range(2, 201):
        k = 2*j-3
        arms = [[1]*j]*6
        cost = formula(arms, k)[1]
        assert cost-(6*j+7+k//2) == 2*j
        assert 7+6*(3*j+1)+k == 20*j+10


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
