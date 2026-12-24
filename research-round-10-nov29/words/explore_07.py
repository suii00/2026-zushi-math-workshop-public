"""Problem 07: Explore interior-perturbed 7-run binary words (ordinary vs abelian squares)."""
from itertools import product
from pathlib import Path


def distinct_squares(w):
    """Return (ordinary_squares, abelian_squares) sets for binary string w."""
    n = len(w)
    ord_sq = set()
    ab_sq = set()
    # Prefix sum of '1's
    pref = [0] * (n + 1)
    for i, ch in enumerate(w):
        pref[i + 1] = pref[i] + (ch == "1")
    for h in range(1, n // 2 + 1):
        for s in range(n - 2 * h + 1):
            c1 = pref[s + h] - pref[s]
            c2 = pref[s + 2 * h] - pref[s + h]
            if c1 == c2:
                fac = w[s : s + 2 * h]
                ab_sq.add(fac)
                if w[s : s + h] == w[s + h : s + 2 * h]:
                    ord_sq.add(fac)
    return ord_sq, ab_sq


def main():
    # Family A: 0^s 1^b 0^a 1^d 0^a 1^b 0^t (middle 1-run perturbed: d != b)
    ord_fails_A = []
    ab_fails_A = []
    for a, b, d, s, t in product(range(1, 6), range(1, 6), range(1, 6), range(1, 5), range(1, 5)):
        w = "0" * s + "1" * b + "0" * a + "1" * d + "0" * a + "1" * b + "0" * t
        goal = len(w) // 4 + 1
        osq, asq = distinct_squares(w)
        if len(osq) < goal:
            ord_fails_A.append((len(w), (a, b, d, s, t), len(osq), len(asq), goal))
        if len(asq) < goal:
            ab_fails_A.append((len(w), (a, b, d, s, t), len(asq), goal))

    ord_fails_A.sort()
    print(f"Family A grid (1..5)^3 x (1..4)^2: ordinary < goal in {len(ord_fails_A)} cases, abelian < goal in {len(ab_fails_A)} cases")
    for item in ord_fails_A[:10]:
        print("  ord fail A:", item)

    # Family B: 0^s 1^b 0^c 1^b 0^a 1^b 0^t (one interior 0-run perturbed: c != a)
    ord_fails_B = []
    ab_fails_B = []
    for a, b, c, s, t in product(range(1, 6), range(1, 6), range(1, 6), range(1, 5), range(1, 5)):
        w = "0" * s + "1" * b + "0" * c + "1" * b + "0" * a + "1" * b + "0" * t
        goal = len(w) // 4 + 1
        osq, asq = distinct_squares(w)
        if len(osq) < goal:
            ord_fails_B.append((len(w), (a, b, c, s, t), len(osq), len(asq), goal))
        if len(asq) < goal:
            ab_fails_B.append((len(w), (a, b, c, s, t), len(asq), goal))

    ord_fails_B.sort()
    print(f"Family B grid (1..5)^3 x (1..4)^2: ordinary < goal in {len(ord_fails_B)} cases, abelian < goal in {len(ab_fails_B)} cases")
    for item in ord_fails_B[:10]:
        print("  ord fail B:", item)

    # Also test extreme aspect ratios where one run is huge
    extreme_ab_fails = 0
    for params in [
        (1, 10, 20, 1, 1), (10, 1, 20, 1, 1), (1, 1, 30, 10, 10), (20, 3, 1, 15, 15),
        (2, 15, 3, 1, 25), (25, 2, 19, 1, 1), (3, 3, 27, 2, 2), (17, 17, 1, 1, 1),
    ]:
        for fam, (p0, p1, p2, s, t) in [("A", params), ("B", params)]:
            w = ("0"*s + "1"*p1 + "0"*p0 + "1"*p2 + "0"*p0 + "1"*p1 + "0"*t) if fam == "A" else ("0"*s + "1"*p1 + "0"*p2 + "1"*p1 + "0"*p0 + "1"*p1 + "0"*t)
            goal = len(w) // 4 + 1
            osq, asq = distinct_squares(w)
            if len(osq) < goal or len(asq) < goal:
                print(f"  extreme {fam} {params}: n={len(w)}, ord={len(osq)}, ab={len(asq)}, goal={goal}")
            if len(asq) < goal:
                extreme_ab_fails += 1
    assert extreme_ab_fails == 0


if __name__ == "__main__":
    main()
