"""Finite examples for the supplement. This uses the direct game recurrence."""
from math import inf, log, sqrt
from verify_tiling import ROWS, fib_value, prefix


def wins(t, a, b, n):
    """Unrestricted winning sizes. Only a single copy of each size is returned."""
    return [d for d in range(1, max(a, b, n)+1)
            if (d <= a and t[tuple(sorted((a-d, b)))][n] > 2*d)
            or (d <= b and t[tuple(sorted((a, b-d)))][n] > 2*d)
            or (d <= n and t[a, b][n-d] > 2*d)]


def count_third(row, end):
    return sum(end-m if v == inf else min(end-m, (v-1)//2)
               for m,v in enumerate(row[:end]))


def main():
    phi = (1+sqrt(5))/2
    t = prefix(50001)
    sums = [0]
    for m in range(1,5):
        sums.append(sums[-1] + fib_value(14+3*(m-1)))
        n = sums[-1] - 8
        ds = wins(t,6,6,n)
        assert ds == sums[1:-1]+[n]
        print(f"m={m} n={n}: {ds}")
    assert 44 not in wins(t,6,6,358) and 44 in wins(t,0,0,366)
    print("n=358, d=44 counterexample reproduced")
    for n in range(359,2501):
        left = [d for d in wins(t,6,6,n) if d >= 11]
        right = [d for d in wins(t,0,0,n+8) if 11 <= d and 3*d < n] + [n]
        assert left == right
    print("Transfer checked for 359 <= n <= 2500")
    print("N      min(27)  max(27)   leading term    (3,4)")
    for N in (1000,10000,50000):
        means = {k: count_third(t[k],N)/N for k in ROWS}
        special = means.pop((3,4))
        assert len(means) == 27 and abs(N*(special - phi**-4)) < 2
        print(f"{N:5d}  {min(means.values()):.6f} {max(means.values()):.6f}"
              f"   {log(N,phi)/(2*sqrt(5)):.6f}    {special:.6f}")


if __name__ == "__main__":
    main()
