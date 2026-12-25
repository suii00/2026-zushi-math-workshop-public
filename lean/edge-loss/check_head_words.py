"""Problem 13. Replay the path part of the short head words, Python 3.12."""


def prices(length, touches, kind, word):
    # The head moves themselves are checked separately in head_rigidity.cpp.
    board = set(range(1, length + 1))
    pair = single = 0

    def supply(i):
        nonlocal pair, single
        if i in board:
            return
        if i == length:
            pair += 1
        else:
            supply(i + 1)
            if i + 1 == length:
                single += 1
            else:
                supply(i + 2)
                board.remove(i + 2)
            board.remove(i + 1)
        board.add(i)

    for move in word:
        supply(1)
        if move == "F":
            if length == 1:
                single += 1
            else:
                supply(2)
                board.remove(2)
        board.remove(1)
    target = range(kind, length + 1 - touches, 2)
    for i in target:
        supply(i)
    assert board == set(target)
    assert pair or single <= 1
    assert touches or pair or single
    return 2 * pair + single, 3 * pair + 2 * single


def main():
    fib = [0, 1]
    for _ in range(24):
        fib.append(sum(fib[-2:]))
    tests = equal = 0
    for length in range(1, 19):
        for touches in (0, 1):
            for size, odd, even in (
                (13, "S F SS", "F SS FS"),
                (14, "S F SS FS SF", "F SS FS SF FF SSS"),
            ):
                h = length + size - 12
                bound = fib[h+1] + 2 - touches, fib[h+2] + 3 - touches
                for k, words in enumerate((odd, even), 1):
                    for word in words.split():
                        cost = prices(length, touches, k, word)
                        assert all(x <= y for x, y in zip(cost, bound))
                        equal += cost == bound
                        tests += 1
                if size == 13 and length >= 2:
                    for word in ("SS", "FS"):
                        cost = prices(length - 1, touches, 1, word)
                        assert all(x <= y for x, y in zip(cost, bound))
                        equal += cost == bound
                        tests += 1
    print("tests", tests, "both bounds attained", equal)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
