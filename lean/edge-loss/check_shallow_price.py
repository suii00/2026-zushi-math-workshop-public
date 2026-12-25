"""Check an omitted S when a full extra vertex supplies a jump."""

from itertools import product


def fill_price(wood, goals, use):
    f, s = (0, 2) if wood else (1, 0)
    for i, z in enumerate(goals, 1):
        assert f + s >= 1
        if i == use:
            assert f > 0
        f, s = f + s - 1 + z, f - (i == use)
        if i >= 9:
            assert min(f, s) >= (10 if i == 9 else 9)
    return 2 * f + s, 3 * f + 2 * s


def main():
    fib = [0, 1]
    for _ in range(24):
        fib.append(sum(fib[-2:]))
    count = 0
    for wood in (True, False):
        for length in range(10, 19):
            j = length + 2 + wood
            odd = [i & 1 for i in range(1, length + 1)]
            base = fill_price(wood, odd, None)
            assert base == (fib[j - 1] + 1 + length % 2,
                            fib[j] + 2 + length % 2)
            for tail in product((0, 1), repeat=length - 9):
                goals = odd[:9] + list(tail)
                if any(a and b for a, b in zip(goals, goals[1:])):
                    continue
                for use in [None] + list(range(10, length + 1)):
                    price = fill_price(wood, goals, use)
                    for k in (0, 1):
                        difference = sum((z - old) * fib[length + 2 + k - i]
                                         for i, (z, old) in enumerate(zip(goals, odd)))
                        if use is not None:
                            difference -= fib[length + 2 + k - use]
                        assert price[k] == base[k] + difference
                        assert price[k] <= fib[j - 1 + k] + 1 + k + goals[-1]
                    count += 1
    print("price pairs", count)


if __name__ == "__main__":
    main()
