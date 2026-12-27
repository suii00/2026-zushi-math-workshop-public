"""Independent counts of rooted forests with marked independent sets."""
from functools import cache
from itertools import combinations, product
from collections import defaultdict
import sys
from square_trees import trees


def times(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


@cache
def polynomial(tree):
    # Entries 0 and 1 exclude and include the root. Multiply the subtrees.
    depth = 0
    no, yes = [1], [0, 1]
    for i in range(1, len(tree)-1):
        if not depth:
            start = i
        depth += 1 if tree[i] == '(' else -1
        if not depth:
            a, b = polynomial(tree[start:i+1])
            no = times(no, [x+y for x,y in zip(a,b)])
            yes = times(yes, a)
    assert not depth
    width = max(len(no),len(yes))
    return tuple(x + [0]*(width-len(x)) for x in (no,yes))


@cache
def expected(n):
    count = 0
    marks = [0]*7
    for i,j,k in combinations(range(1,n),3):
        for row in product(*map(trees,(i,j-i,k-j,n-k))):
            if row > row[::-1]:
                continue
            count += 1
            poly = [1]
            for t, use in zip(row,(1,0,0,1)):
                poly = times(poly,polynomial(t)[use])
            for r, value in enumerate(poly[:7]):
                marks[r] += value
    return count, marks


def main():
    samples = defaultdict(dict)
    for line in sys.stdin:
        words = line.split()
        if words[0] == "part":
            i,parts = int(words[1]),int(words[3])
            words = words[4:]
        else:
            i,parts = 0,1
        n,r = map(int,words[:2])
        assert words[2::2] == ['forests','marks','checks','shortcuts','depth']
        row = samples[n,r,parts]
        assert i not in row
        row[i] = tuple(map(int,words[3::2]))
    todo = {(n,r) for r in range(3,7) for n in range(r+9,16)}
    for (n,r,parts),row in sorted(samples.items()):
        todo.remove((n,r))
        assert set(row)==set(range(parts))
        totals = [(max if j==4 else sum)(z) for j,z in enumerate(zip(*row.values()))]
        count, marks = expected(n)
        assert totals[:2] == [count,marks[r]]
        print(n,r,*totals)
    assert not todo


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
