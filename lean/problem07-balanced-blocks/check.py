"""Cross-check the balanced-block minimum with Python 3.12 and no Lean input."""

from itertools import product


def factors(n):
    # A shortest covering sequence of blocks starts 0 or 1 bit before the cut.
    return {
        "".join(blocks)[offset : offset + n]
        for offset in (0, 1)
        for blocks in product(("01", "10"), repeat=(n + offset + 1) // 2)
    }


def squares(w):
    # Equal lengths and equal counts of ones characterize binary anagrams.
    ones = [0]
    for c in w:
        ones.append(ones[-1] + int(c))
    return {
        w[i : i + 2 * h]
        for h in range(1, len(w) // 2 + 1)
        for i in range(len(w) - 2 * h + 1)
        if ones[i] + ones[i + 2 * h] == 2 * ones[i + h]
    }


def main():
    extra = {4: {"0010", "0100"}, 5: {"00101", "01001", "01011", "01101"}}
    flip = str.maketrans("01", "10")
    total = 0
    for n in range(25):
        scores = {w: len(squares(w)) for w in factors(n)}
        total += len(scores)
        best = min(scores.values())
        winners = {w for w, score in scores.items() if score == best}
        starts_zero = {("01" * n)[:n]} | extra.get(n, set())
        assert best == n // 4 + max(n - 1, 0) // 4, n
        assert winners == starts_zero | {w.translate(flip) for w in starts_zero}, n
        if n in (4, 5, 6):
            print(n, best, *sorted(winners))
    assert total == 40903
    assert "000100" not in factors(6) and squares("000100") == {"00"}
    print("lengths 0..24, distinct words checked:", total)


if __name__ == "__main__":
    main()
