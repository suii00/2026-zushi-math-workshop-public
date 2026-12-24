"""Problem 03 (Round 12): Independent exact retrograde DP verification of the 6-family
simultaneous induction block {E_1, E_2, E_3, K, V, U, B, D} and the 4-branch Zeckendorf
opening partition for (3, 4, c; inf) in Global Fibonacci Nim (Larsson & Rubinstein-Salzedo,
arXiv:1509.08527, Theorem 19)."""
import sys

sys.setrecursionlimit(10000)

F = [1, 2]
while F[-1] < 50000:
    F.append(F[-1] + F[-2])


def z1(n):
    if n < 0:
        return -1
    if n == 0:
        return 10**9
    rem = n
    last = 10**9
    for f in reversed(F):
        if f <= rem:
            rem -= f
            last = f
    return last


def main():
    # 1. Verify exact 4-branch partition of all c in [0, 20000]
    for c in range(20001):
        b1 = z1(c) >= 3
        b2 = c >= 1 and z1(c - 1) >= 5
        b3 = c >= 2 and z1(c - 2) >= 5
        b4 = c >= 4 and z1(c - 4) >= 8
        assert (b1 + b2 + b3 + b4) == 1, f"Partition failed at c={c}"
    print("Zeckendorf 4-branch partition verified for all c in [0, 20000]: 0 violations.")

    # 2. Independent exact retrograde DP for reachable caps r >= 2 up to n <= 150
    memo = {}

    def is_win(a, b, c, r):
        a, b, c = sorted((a, b, c))
        if c == 0:
            return False
        r = min(r, c)
        key = (a, b, c, r)
        if key in memo:
            return memo[key]
        for idx, val in enumerate((a, b, c)):
            for k in range(1, min(val, r) + 1):
                nh = [a, b, c]
                nh[idx] -= k
                if not is_win(nh[0], nh[1], nh[2], 2 * k):
                    memo[key] = True
                    return True
        memo[key] = False
        return False

    N_MAX = 150
    counts = {"E1": 0, "E2": 0, "E3": 0, "K": 0, "V": 0, "U": 0, "B": 0, "D": 0, "main": 0}
    for n in range(N_MAX + 1):
        if z1(n) >= 3:
            assert not is_win(3, 3, n, 2), f"main C1 fail n={n}"
        elif n >= 1 and z1(n - 1) >= 5:
            assert not is_win(2, 4, n, 2), f"main C2 fail n={n}"
        elif n >= 2 and z1(n - 2) >= 5:
            assert not is_win(1, 4, n, 4), f"main C3 fail n={n}"
        else:
            assert n >= 4 and z1(n - 4) >= 8 and not is_win(0, 4, n, 6), f"main C4 fail n={n}"
        counts["main"] += 1

        z = z1(n)
        for a in (1, 2, 3):
            for r in range(2, min(n + 5, z - 1) + 1):
                counts[f"E{a}"] += 1
                assert not is_win(a, a, n, r), f"E{a} fail n={n}, r={r}"
        if n >= 4 and z1(n - 4) >= 8:
            counts["K"] += 1
            assert not is_win(1, 2, n, 2), f"K fail n={n}"
            counts["D"] += 1
            assert not is_win(0, 4, n, 6), f"D fail n={n}"
        if n >= 1 and z1(n - 1) >= 5:
            counts["V"] += 1
            assert not is_win(1, 3, n, 2), f"V fail n={n}"
            counts["B"] += 1
            assert not is_win(2, 4, n, 2), f"B fail n={n}"
        if n >= 2:
            zu = z1(n - 2)
            for r in range(2, min(n + 5, zu - 1) + 1):
                counts["U"] += 1
                assert not is_win(1, 4, n, r), f"U fail n={n}, r={r}"

    # Verify the two documented subtle traps from LRS Theorem 19's proof sketch
    assert not is_win(3, 3, 5, 2)
    assert is_win(3, 3, 3, 4)
    assert not is_win(3, 3, 0, 6)
    assert is_win(0, 1, 2, 6)
    print(f"Independent DP check (n<={N_MAX}, r>=2, {len(memo)} states): 0 errors, counts={counts}")


if __name__ == "__main__":
    main()
