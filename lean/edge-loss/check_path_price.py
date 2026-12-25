"""Exact coefficient and reverse-letter tests for the bounded-head argument."""

from itertools import product


def lift(word, target):
    full = True
    out = []
    for x in word:
        if x == "R":
            if full:
                out.append("E")
            full = True
        else:
            if not full:
                out.append("F")
            full = False
            if x == "F":
                out.append("S")
            if x == "E":
                out.append("R")
    if full != bool(target):
        out.append("E" if full else "F")
    return "".join(out)


def coefficients(word):
    return (word.count("F") + word.count("E"),
            word.count("S") + word.count("R"))


def check_lift(word, target):
    v = lift(word, target)
    p, b = coefficients(word)
    q, c = coefficients(v)
    assert c == p
    diff = v.count("E") - word.count("R")
    assert q == p + b + target - 1 + 2 * diff
    if word.strip("R"):
        assert diff <= 0
    return v, diff


def simple(word):
    return not ({"E", "R"} & set(word[1:]))


def words():
    trials = tight = 0
    first = set()
    for size in range(1, 9):
        for letters in product("FSER", repeat=size):
            w = "".join(letters)
            v, a = check_lift(w, 1)
            u, b = check_lift(v, 0)
            _, c = check_lift(u, 1)
            trials += 1
            if w.strip("R") and a == b == c == 0:
                assert simple(v) and v.endswith("F"), (w,v,u)
                tight += 1
                first.add(v[0])
            if simple(w) and w.strip("R"):
                assert simple(v)
                assert simple(check_lift(w, 0)[0])
    assert first == set("FSER")
    print("words", trials, "three equalities", tight)


def prices():
    fib = [0, 1]
    for _ in range(130):
        fib.append(sum(fib[-2:]))
    count = 0
    for m in range(25, 121):
        for z in (0, 1):
            p = fib[m - 13] + z
            b = fib[m - 14] + 1 - z
            assert 2 * p + b == fib[m - 11] + 1 + z
            assert 3 * p + 2 * b == fib[m - 10] + 2 + z
            # One more equality with target 1-z.
            assert p + b - z == fib[m - 12] + 1 - z
            assert p == fib[m - 13] + z
            count += 1
    print("price identities", count)


if __name__ == "__main__":
    words()
    prices()
