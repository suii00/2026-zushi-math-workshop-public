"""Separate winning reductions of the two small heaps from reductions of the third."""
from array import array
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'research-round-1/01-03'))
from complements import thresholds


def rows(limit):
    table = {}
    infinity = 2 * limit + 1
    for a in range(7):
        for b in range(a, 7):
            row = array('I')
            active = []
            for n in range(limit + 1):
                while active and active[-1][1] < n:
                    active.pop()
                best = n - active[-1][0] if active else infinity
                for heap, other in {(a, b), (b, a)}:
                    for t in range(1, min(heap+1, best)):
                        low, high = sorted((heap-t, other))
                        if table[low, high][n] > 2*t:
                            best = t
                            break
                row.append(best)
                if best >= 3:
                    active.append((n, n + (best-1)//2))
            table[a,b] = row
    return table, infinity


def main():
    fib = [0,1]
    while len(fib) <= 27:
        fib.append(sum(fib[-2:]))
    table, inf = rows(fib[-1]-8)
    check, sentinel = thresholds(6,6,600)
    for (a,b), row in table.items():
        assert [min(v,sentinel) for v in row[:601]] == check[a][b]
    row = table[6,6]
    cuts = []
    envelope = (0,0)
    for n in range(1, len(row)):
        if n+8 in fib and n>=13:
            j = fib.index(n+8)
            small = [table[6-t,6][n] for t in range(1,7)]
            wins = [t for t,v in enumerate(small,1) if v>2*t]
            print(j, n, row[n], small, 'small wins', wins,
                  'partial-third margin', n-envelope[0])
            whole_only = row[n]==n
            if n>6: assert whole_only == (not wins and n > envelope[0])
        # The endpoint used only positive remainder m, excluding the full take to 0.
        assert row[n] != inf
        envelope = max(envelope, (n+(row[n]-1)//2,n))
        if n > 6 and row[n]==n:
            cuts.append(n)
    print('all full-take-only n > 6:',cuts)
    print('off F_j-8:', [n for n in cuts if n+8 not in fib])


if __name__ == '__main__':
    main()
