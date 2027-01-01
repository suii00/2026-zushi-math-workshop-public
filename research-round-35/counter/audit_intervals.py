"""問題13。区間を逆に分割した出力と、通常版3ファイルを比較する。"""
from pathlib import Path
import sys


def rooted_trees(n):
    """Logarithmic derivative of T(z)/z = product (1-z^j)^(-[z^j]T)."""
    t = [0, 1]
    for i in range(2, n+1):
        total = sum(d*t[d]*t[i-j] for j in range(1, i) for d in range(1, j+1) if j % d == 0)
        count, remainder = divmod(total, i-1)
        assert remainder == 0
        t.append(count)
    return t


def summarize(lines):
    representatives = intervals = states = depth = 0
    prefixes = []
    for line in lines:
        columns = line.split()
        if columns[0].isdecimal():
            size, calls, protected, endpoint, visits, levels = map(int, columns[-6:])
            assert 0 <= size <= calls <= visits
            assert 0 <= protected and 0 <= endpoint and protected + endpoint <= calls - size
            assert 0 <= levels <= min(253, protected + endpoint)
            representatives += size
            intervals += calls
            states += visits
            depth = max(depth, levels)
            columns = columns[:-5]
        prefixes.append(columns)
    return prefixes, (representatives, intervals, states, depth)


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    last = rooted_trees(24)[23:]
    assert last == [268282855, 743724984]
    print("trees", *last)
    standard = []
    for filename in ("equal.txt", "cycles.txt", "surplus.txt"):
        standard.extend(Path(__file__).with_name(filename).read_text().splitlines())
    original, a = summarize(standard)
    reversed_order, b = summarize(sys.stdin)
    assert original == reversed_order and a[0] == b[0] == 27740
    assert b[1:] != a[1:]
    print("standard", *a)
    print("reversed", *b)


if __name__ == "__main__":
    main()
