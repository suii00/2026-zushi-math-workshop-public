"""Exact direct moves for DoubleHub.md. No LP and no quotient by symmetry."""
from collections import deque
from functools import cache
from itertools import permutations

X, Y, C, A, B = range(5)
# height on x and y; arm values in order (0,0),(0,1),(0,2),(1,0),(1,1),(1,2)
prices = {
    'H': (3, 1, 1, (-2, 0, 0, 0, 2, 4)),
    'G': (5, 2, 3, (-3, -1, 0, 0, 3, 6)),
    'K': (4, 1, 2, (0, 0, 0, 3, 3, 5)),
    'M': (5, 1, 2, (-3, 0, 0, 0, 3, 6)),
    'Y': (1, 1, 0, (0, 1, 2, 0, 1, 2)),
}


class Board:
    def __init__(self, s, chord):
        self.s = s
        self.chord = chord
        self.n = 3*s+2
        self.all = (1<<self.n)-1
        self.edges = [(X,Y)] if chord else []
        for c in range(2,self.n,3):
            self.edges += [(X,c),(c,c+1),(c,c+2),(Y,c+1),(Y,c+2)]
        self.adj = [set() for _ in range(self.n)]
        for i,j in self.edges:
            self.adj[i].add(j)
            self.adj[j].add(i)
        self.pairs = [(1<<i)+(1<<j) for i,j in self.edges]
        self.jumps = [(1<<i | 1<<j, 1<<k) for j,nb in enumerate(self.adj)
                      for i,k in permutations(nb,2)]
        self.opening = (X,Y,C,A)

    def stable(self, state):
        return all(state & v != v for v in self.pairs)

    def moves(self, state, root=None):
        for take, give in self.jumps:
            if state & (take|give) == take:
                yield state ^ take ^ give, 1
        if root is not None:
            p = 1<<root
            if state & p:
                yield state^p, 1
                for j in self.adj[root]:
                    yield state^p^(1<<j), 1
            else:
                yield state|p, 0

    def value(self, mode, state):
        _, x, y, tab = prices[mode]
        z = x*(state & 1)+y*((state>>1)&1)
        for c in range(2,self.n,3):
            z += tab[3*((state>>c)&1)+((state>>(c+1))&3).bit_count()]
        return z

    def check(self, mode):
        d = prices[mode][0]
        root = None if mode=='G' else Y
        count = 0
        for u in range(self.all+1):
            for w, paid in self.moves(u,root):
                margin = d*paid-self.value(mode,u)+self.value(mode,w)
                assert margin >= 0, (mode,u,w,margin)
                count += 1
        first = self.all^(1<<C)
        slack = min(d-self.value(mode,first)+self.value(mode,t)
                    for t,_ in self.moves(first))
        return count,slack

    def best(self):
        @cache
        def from_board(u):
            return max((from_board(w) for w,_ in self.moves(u)),
                       default=u.bit_count())

        vals = tuple(from_board(self.all^(1<<j)) for j in self.opening)
        from_board.cache_clear()
        return vals

    def least(self, root, last=None):
        dist = {self.all:0}
        todo = deque(dist)
        while todo:
            u = todo.popleft()
            k = dist[u]
            if self.stable(u) and (last is None or u&3 == last):
                return k
            for w, paid in self.moves(u,root):
                if k+paid < dist.get(w,1000):
                    dist[w] = k+paid
                    (todo.append if paid else todo.appendleft)(w)
        raise AssertionError("no terminal state")

    def check_block(self, start, seq, ended):
        u = self.all-3+start
        for a,b,c in seq:
            assert a in self.adj[b] and c in self.adj[b] and a!=c
            take,give = 1<<a | 1<<b, 1<<c
            assert u & (take|give)==take
            u ^= take|give
        assert u&3==start and self.stable(u) and u.bit_count()==ended+start


def run():
    for mode in prices:
        print("local",mode,*Board(2,mode not in ('H',)).check(mode))
    h = Board(3,False)
    h.check_block(0,[(4,2,0),(5,6,1),(10,1,4),(0,8,10)],5)
    h.check_block(1,[(5,6,1),(10,1,6),(0,8,10),(4,2,0)],5)
    Board(5,True).check_block(0,[(4,2,0),(8,0,1),(16,1,4),
                                 (7,5,0),(11,0,1),(15,1,7)],9)
    for chord in (False,True):
        for s in range(1,6):
            f = Board(s,chord)
            vals = f.best()
            mx, my = f.least(X), f.least(Y)
            print("G" if chord else "H",s,*vals,mx,my)
            if chord:
                g = (9*s+3)//5
                want = [(9*s+2)//5,g,g,g]
                if s==3:
                    want[0] += 1
                if s==4:
                    want[1:] = [8]*3
                assert f.least(Y,0)==my==(6*s+7)//5
                for j,hole in enumerate(f.opening):
                    u = f.all ^ (1<<hole)
                    # The induction only needs a lower bound with x,y vacant.
                    @cache
                    def empty(w):
                        if f.stable(w):
                            return w.bit_count() if w&3==0 else -1
                        return max(empty(t) for t,_ in f.moves(w))
                    assert empty(u)==(9*s+(2 if j==0 else 3))//5
                    empty.cache_clear()
            else:
                g = (5*s+3)//3
                z = (5*s+4)//3 if s>1 else 2
                want = [g,g,z,z]
                assert my==(4*s+3)//3
            assert vals==tuple(want)
            assert mx==s+1+int(not chord and s==1)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run()
