"""Complementary values on a finite box for Global Fibonacci Nim, LRS Q21."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2] / 'problems/03-global-fibonacci-nim'))
from verify_cancellation import wins


def thresholds(max_first, max_second, cap):
    infinity = 2 * max(cap, max_first, max_second) + 1
    result = []
    for a in range(max_first+1):
        result.append([])
        for b in range(max_second+1):
            row = []
            result[a].append(row)
            for n in range(cap+1):
                for k in range(1, max(n,a,b)+1):
                    if (k<=a and result[a-k][b][n] > 2*k or
                        k<=b and result[a][b-k][n] > 2*k or
                        k<=n and row[n-k] > 2*k):
                        row.append(k)
                        break
                else:
                    row.append(infinity)
    return result, infinity


def main():
    cap = 512
    data, infinity = thresholds(5, 24, cap)
    assert infinity>2*cap
    checked = 0
    for a in range(6):
        for b in range(a,25):
            for n in range(33):
                losing = not wins(a,b,n,max(a,b,n))
                assert losing == (data[a][b][n]==infinity)
                checked += 1
    # LRS arXiv v1 Table 1, rows 1..5, columns 0..15. None at (3,4)
    # and its transposition is a theorem of LRS, not inferred from this box.
    published = [
        [1,0,4,6,2,9,3,11,12,5,14,7,8,17,10,16],
        [2,4,0,7,1,10,11,3,19,15,5,6,14,24,12,9],
        [3,6,7,0,None,11,1,2,16,12,13,5,9,10,17,18],
        [4,2,1,None,0,7,10,5,17,16,6,18,13,12,19,69],
        [5,9,10,11,7,0,35,4,15,1,2,3,18,22,23,8],
    ]
    for a, entries in enumerate(published,1):
        for b,expected in enumerate(entries):
            found=[n for n in range(cap+1) if data[a][b][n]==infinity]
            assert found == ([] if expected is None else [expected]), (a,b,found)
    print(f'control entries matched: 80; direct initial-limit checks: {checked}')
    print('a,b=16..24; entries list unique complements found at n<=512')
    for a in range(1,6):
        entries=[]
        for b in range(16,25):
            found=[n for n in range(cap+1) if data[a][b][n]==infinity]
            assert len(found)<=1
            entries.append(found[0] if found else None)
        print(f'a={a}: {entries}')


if __name__ == '__main__':
    main()
