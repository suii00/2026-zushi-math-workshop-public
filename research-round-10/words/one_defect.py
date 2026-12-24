"""Check the claimed square sets by enumerating literal substrings."""
from itertools import combinations


def square_sets(word):
    ones = [0]
    for c in word:
        ones.append(ones[-1] + (c == "1"))
    abelian, ordinary = set(), set()
    for h in range(1, len(word) // 2 + 1):
        for i in range(len(word) - 2 * h + 1):
            mid, end = i + h, i + 2 * h
            if ones[i] + ones[end] == 2 * ones[mid]:
                factor = word[i:end]
                abelian.add(factor)
                if word[i:mid] == word[mid:end]:
                    ordinary.add(factor)
    return abelian, ordinary


def check(a, d):
    z = "0" * a
    middle = "1" * d
    w = "01" + z + middle + z + "10"
    abelian, ordinary = square_sets(w)
    unary = {"0" * (2 * h) for h in range(1, a // 2 + 1)} | {"1" * (2 * h) for h in range(1, d // 2 + 1)}
    pair = ("0" if a % 2 else "") + "1" + z + "1"
    mixed = {pair, pair[::-1]}
    if d % 2:
        whole = "1" + z + middle + z
        mixed.update((whole, whole[::-1]))
    else:
        mixed.update("0" * j + middle + "0" * j for j in range(1, a + 1))
        mixed.update((w, w[1:-1]))
    assert ordinary == unary
    assert abelian == unary | mixed
    assert len(mixed) == 3 + a % 2 + (a if d % 2 == 0 else 0)
    if d == 3:
        assert len(abelian) == len(w) // 4 + 3


def shortest():
    for n in range(7, 12):
        failures = []
        for cuts in combinations(range(1, n), 6):
            ends = (0,) + cuts + (n,)
            runs = tuple(b-a for a,b in zip(ends, ends[1:]))
            # Only the middle five runs must have the same length for each
            # colour after removal of the one changed position.
            if not any(all(len({runs[j] for j in span if j != k}) <= 1
                           for span in ((1,3,5), (2,4))) for k in range(1,6)):
                continue
            word = "".join(str(k % 2) * length for k, length in enumerate(runs))
            _, ordinary = square_sets(word)
            if len(ordinary) < n // 4 + 1:
                failures.append(runs)
        if failures:
            print("shortest ordinary-square failure", n, "all run tuples", failures)
            return
    raise AssertionError("no counterexample")


if __name__ == "__main__":
    for a in range(2, 161):
        for d in range(3, 21):
            check(a, d)
    print("exact abelian and ordinary factor sets checked on 2,862 words, 2 <= a <= 160, 3 <= d <= 20")
    shortest()
