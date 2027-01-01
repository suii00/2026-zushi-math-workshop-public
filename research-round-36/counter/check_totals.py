"""第36巡の保存記録だけで候補・区画・合計を照合する。ゲームは実行しない。"""

from collections import defaultdict
from pathlib import Path

from count import candidates

HERE = Path(__file__).resolve().parent


def inspect(name, size, cases, partial=False):
    lines = (HERE / name).read_text(encoding="utf-8").splitlines()
    assert lines and len(lines) % 2 == 0
    headers, ids = {}, defaultdict(set)
    sums = [0]*4
    for first, second in zip(lines[::2], lines[1::2], strict=True):
        header = tuple(map(int, first.split()))
        n, a, b, r, u, p, _, _, _, expressions, _, raw, shapes = header
        assert n == size and p == a-b-r >= 0
        if size in (23, 24):
            assert size == 2*b+r
            key = a, b, r, u
        else:
            assert u == n-2*b-r >= 0
            key = a, b, r
        assert key in cases and expressions >= raw >= shapes > 0
        *counts, status = second.split()
        part, pieces, done, calls, protected, endpoints, visits, depth = map(int, counts)
        assert status == "verified" and 0 <= part < pieces <= 8
        assert done == len(range(part, shapes, pieces)) and 0 < done <= calls <= visits
        assert min(depth, protected, endpoints) >= 0 and protected+endpoints <= calls-done
        if key not in headers:
            headers[key] = header, pieces
            sums[0] += expressions
        assert headers[key] == (header, pieces) and part not in ids[key]
        ids[key].add(part)
        sums[1] += done
        sums[2] += calls
        sums[3] += visits
    assert headers.keys() == cases
    for key, (header, pieces) in headers.items():
        if partial:
            assert pieces == 8 and ids[key] == {0}
            remaining = [len(range(i, header[-1], pieces)) for i in range(1, pieces)]
            assert remaining == [22357]*7 and sums[1]+sum(remaining) == header[-1]
        else:
            assert ids[key] == set(range(pieces))
    print(name, len(headers), len(lines)//2, *sums)
    return sums


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    small = {(a, 11, r) for a in (13, 14) for r in range(a-13, a-10)}
    major = {(a, b, r) for a in range(12, 15) for b in range(12, a+1)
             for r in range(a-b+1)}
    assert set(candidates(28)) == major | small and len(major) == 10 and len(small) == 6
    equal = {row for row in major if row[0] == row[1]}
    odd = {row for row in major if row[0]-row[1] == row[2] > 0}
    results = [inspect("equal28.txt", 28, equal),
               inspect("odd28.txt", 28, odd),
               inspect("pairs28.txt", 28, major-equal-odd)]
    total = list(map(sum, zip(*results, strict=True)))
    assert total == [753041502291539, 416964, 1257304, 9571527634]
    print("28 major", *total)
    for a in (13, 14):
        tr = inspect(f"trimmed{a+10}.txt", a+10, {(a, 11, a-12, s) for s in (3, 4)})
        assert tr[1:3] == ([56, 62] if a == 13 else [348, 352])
    next_cases = {row for row in candidates(29) if row[1] >= 12}
    perfect = {row for row in next_cases if 2*row[1]+row[2] == 29}
    assert len(next_cases) == 19 and perfect == {(15, 14, 1)}
    part = inspect("partial29.txt", 29, perfect, partial=True)
    assert part == [37981110158413, 22358, 74456, 1525771765]
    print("29 pending", 7*22357, "other cases", len(next_cases-perfect))


if __name__ == "__main__":
    main()
