"""Complementary-value witnesses and low Zeckendorf terms for the equal pair 6."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-1/01-03"))
from complements import thresholds
from verify_cancellation import wins


def equal_six_thresholds(cap):
    """For the third heap, an earlier m is a winning target on an interval of n."""
    table = {}
    infinity = 2 * cap + 1
    for a in range(7):
        for b in range(a, 7):
            row = []
            stack = []
            for n in range(cap + 1):
                while stack and stack[-1][1] < n:
                    stack.pop()
                best = n - stack[-1][0] if stack else infinity
                for heap, other in ((a, b), (b, a)):
                    for take in range(1, min(heap + 1, best)):
                        left = heap - take
                        if table[min(left, other), max(left, other)][n] > 2 * take:
                            best = take
                            break
                row.append(best)
                if best >= 3:
                    stack.append((n, n + (best - 1) // 2))
            table[a, b] = row
    return table[6, 6]


def summands(n):
    fib = [1, 2]
    while fib[-1] < n:
        fib.append(sum(fib[-2:]))
    result = []
    for f in reversed(fib):
        if n >= f:
            result.append(f)
            n -= f
    return tuple(reversed(result))


def main():
    data, infinity = thresholds(10, 24, 512)
    for a in range(6, 11):
        found = []
        for b in range(16, 25):
            n, = (n for n, value in enumerate(data[a][b]) if value == infinity)
            assert not wins(a, b, n, max(a, b, n))
            found.append(n)
        print("complements", a, found)

    cap = 10938
    by_interval = equal_six_thresholds(cap)
    ordinary, sentinel = thresholds(6, 6, cap)
    assert by_interval == ordinary[6][6] and by_interval[0] == sentinel
    for earlier, later in ((4, 12), (232, 609), (4173, 10938)):
        first, second = summands(earlier), summands(later)
        assert second[:len(first)] == first and by_interval[earlier] != by_interval[later]
        print("shared summands", first, "n and thresholds", earlier, by_interval[earlier],
              later, by_interval[later])


if __name__ == "__main__":
    main()
