"""Problem 03: Analyze Zeckendorf structure of k*(c) in (3, 4, c) for 0 <= c <= 1000."""
import subprocess


def zeckendorf(n):
    if n == 0:
        return []
    fibs = [1, 2]
    while fibs[-1] + fibs[-2] <= n:
        fibs.append(fibs[-1] + fibs[-2])
    terms = []
    for f in reversed(fibs):
        if f <= n:
            terms.append(f)
            n -= f
    return sorted(terms)


def main():
    # Compute exact table up to c=200 directly in Python (matching fib_nim_34.cpp)
    # Wait: let's read fib_nim_34.cpp or write a tiny helper? Even simpler: extend fib_nim_34.cpp
    # to dump (c, k*, pile, has_direct) for c=0..1000, or run DP up to c=200!
    # Actually let's check c=0..30 from fib_nim_34.log first and test Zeckendorf hypothesis!
    sample = {
        0: 1, 1: 1, 2: 2, 3: 1, 4: 3, 5: 1, 6: 1, 7: 2,
        8: 1, 9: 1, 10: 2, 11: 1, 12: 3, 13: 1, 14: 1, 15: 2,
        16: 1, 17: 3, 18: 1, 19: 1, 20: 2, 21: 1, 22: 1, 23: 2,
        24: 1, 25: 3, 26: 1,
        986: 2, 987: 1, 988: 1, 989: 2, 990: 1, 991: 3, 992: 1,
        993: 1, 994: 2, 995: 1, 996: 1, 997: 2, 998: 1, 999: 3, 1000: 1
    }
    for c, k in sorted(sample.items()):
        z = zeckendorf(c)
        zmin = z[0] if z else 0
        print(f"c={c:4d}: k*={k}, z_min={zmin:4d}, zeck={z[:4]}")


if __name__ == "__main__":
    main()
