"""Finite Van Eck checks for the three proposed auxiliary statements.

Run from repository root: python3 -B research-round-12/check12.py
The finite output is evidence only for the stated prefix.
"""

from fractions import Fraction

LIMIT = 20_000_000
MEX_LIMIT = 1_000_000
D_LIMIT = 5_000


def main() -> None:
    last = {}
    first = {}
    value = 0
    last_zero = None
    largest_zero_gap = (0, 0, 0)
    for n in range(LIMIT):
        if value not in first:
            first[value] = n
        if value == 0:
            if last_zero is not None and n - last_zero > largest_zero_gap[0]:
                largest_zero_gap = (n - last_zero, last_zero, n)
            last_zero = n
        previous = last.get(value)
        last[value] = n
        value = 0 if previous is None else n - previous

    mex = 0
    maximum = (Fraction(0), 0, 0, 0)
    missing_future = 0
    deadline_failures = []
    for n in range(100, MEX_LIMIT + 1):
        while first.get(mex, LIMIT) < n:
            mex += 1
        t = first.get(mex)
        if t is None:
            missing_future += 1
        else:
            ratio = Fraction(t, n)
            if ratio > maximum[0]:
                maximum = (ratio, n, mex, t)
            if t >= 3 * n:
                deadline_failures.append((n, mex, t))

    unseen_d = [d for d in range(13, D_LIMIT + 1) if d not in first]
    square_failures = [
        (d, first[d]) for d in range(13, D_LIMIT + 1)
        if d in first and first[d] > d * d
    ]
    print(f"terms={LIMIT}, distinct_values={len(first)}")
    print(f"mex N=100..{MEX_LIMIT}: max_ratio={maximum[0]} at N={maximum[1]}, mex={maximum[2]}, first={maximum[3]}")
    print(f"mex deadline t(mex)<3N failures={len(deadline_failures)}, first={deadline_failures[:5]}, no_first_within_prefix={missing_future}")
    print(f"first occurrence d=13..{D_LIMIT}: unseen={len(unseen_d)}, first_unseen={unseen_d[:5]}, t(d)>d^2 failures={len(square_failures)}, first={square_failures[:5]}")
    print(f"maximum zero gap={largest_zero_gap[0]} between indices {largest_zero_gap[1]} and {largest_zero_gap[2]}")


if __name__ == "__main__":
    main()
