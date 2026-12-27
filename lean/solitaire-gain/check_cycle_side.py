"""CycleSide.md. Replay an arbitrary exterior word on a marked cycle."""
from collections import defaultdict, deque
from functools import cache
from check_example import jumps

# b=0, y=1. Codes for original, and alternatives P,U,L.
ORIG, FRAME, REMOVE, TRANSFER = range(4)


def check(n, marks, counterexample=False):
    flag = 1 << n
    cycle = [(i,(i+1) % n) for i in range(n)]
    frame = cycle + [(0,n),(n,n+1),(n+1,1)]
    area = [cycle[1:], frame, cycle, cycle]
    paths = [[((1 << i) | (1 << j),1 << l) for i,j,l in jumps(g)] for g in area]
    sites = [i for i in range(n) if marks >> i & 1]

    @cache
    def reach(s, mode):
        # The high bit is a in P, and "already used" in U,L.
        seen = {s}
        todo = [s]
        for t in todo:
            next_states = [t ^ take ^ put for take,put in paths[mode]
                           if t & (take | put) == take]
            if not t & flag and ((mode == REMOVE and t & 3 == 3)
                                 or (mode == TRANSFER and t & 3 == 2)):
                next_states.append((t ^ 3) | flag)
            for u in next_states:
                if u not in seen:
                    seen.add(u)
                    todo.append(u)
        return frozenset(seen)

    def expand(boards, mode):
        return frozenset().union(*(reach(s,mode) for s in boards))

    @cache
    def step(s, mode, i, char):
        bit = 1 << i
        if bool(s & bit) != (char != 'C'):
            return frozenset()
        if char in 'CD':
            return reach(s ^ bit, mode)
        neighbours = (1 << (a+b-i) for a,b in area[mode] if i in (a,b))
        return expand((s ^ bit ^ other for other in neighbours
                       if bool(s & other) == (char == 'L')),mode)

    @cache
    def read(states, mode, i, char):
        return frozenset().union(*(step(s,mode,i,char) for s in states))

    covers = [s for s in range(flag) if all(s >> i & 1 or s >> j & 1 for i,j in cycle)]

    def start(s):
        same = [t for t in covers if t & s & marks == s & marks]
        k = s.bit_count()
        pp = (flag | t | x for t in same for x in (0,2*flag)
              if (t & 2 or x) and t.bit_count()+bool(x) <= k+1)
        uu = (t | 2 for t in same if t & 3 == 1 and t.bit_count() <= k)
        ll = (t for t in same if t & 2 and t.bit_count() <= k+1)
        return (reach(s,ORIG), expand(pp,FRAME),
                expand(uu,REMOVE), expand(ll,TRANSFER))

    def success(s, p, u, l):
        if (s | flag) in p:
            return True
        return ((s ^ 1) | flag) in (u if s & 1 else l)

    if counterexample:
        assert n == 8 and sites == [5] and 117 in covers
        all_sets = start(117)
        for char in "CCUCUUCUCUCCUC":
            all_sets = tuple(read(states,mode,5,char)
                             for mode,states in enumerate(all_sets))
        original,p,u,l = all_sets
        assert 90 in original and not success(90,p,u,l)
        return tuple(map(len,all_sets))

    records = defaultdict(list)
    pending = deque()

    def below(x,y):
        return all(a <= b for a,b in zip(x,y))

    def queue(boards, alternatives):
        p = alternatives[0]
        for s in boards:
            if (s | flag) in p:
                continue
            old = records[s]
            if any(below(row,alternatives) for row in old):
                continue
            records[s] = [row for row in old if not below(alternatives,row)] + [alternatives]
            pending.append((s,alternatives))

    for s in covers:
        if not s & 2:
            original,*others = start(s)
            queue(original,tuple(others))
    while pending:
        s,others = pending.popleft()
        assert success(s,*others)
        for i in sites:
            for char in 'CDLU':
                result = step(s,ORIG,i,char)
                if result:
                    alt = tuple(read(row,mode,i,char) for mode,row in enumerate(others,1))
                    queue(result,alt)
    return sum(map(len,records.values()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n in range(3,8):
        for marks in range(1,1 << n):
            if marks.bit_count() == 1 or marks in {
                3:{3,6}, 4:{6}, 5:{17,26}, 6:{6,17,33}, 7:{17}
            }[n]:
                print(n,marks,check(n,marks),flush=True)
    print("failure",check(8,32,True))
