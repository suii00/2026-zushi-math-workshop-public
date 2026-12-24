"""Search for counterexamples to the two short witness families and the full bound.

Run from the repository root with python3 research-round-15/words/check_central_defect.py.
The parameters (m,j,a,b,s,t) use the proof's one-based numbering of the long run.
"""

from itertools import product


def require(condition, parameters, message):
    if not condition:
        raise AssertionError(f"{parameters}: {message}")


def make_word(m, j, a, b, s, t):
    runs = ["1" * (b + (i == j)) for i in range(1, m + 1)]
    return "0" * s + ("0" * a).join(runs) + "0" * t


def balanced(factor):
    half, odd = divmod(len(factor), 2)
    return not odd and factor[:half].count("1") == factor[half:].count("1")


def old_families(m, j, a, b, s, t):
    left, right = j - 1, m - j
    q = max(left, right)
    period = a + b
    block = "1" * b + "0" * a if left >= right else "0" * a + "1" * b
    clean = block * q
    mixed = {
        clean[start:start + length]
        for length in range(2 * period, len(clean) + 1, 2 * period)
        for start in range(len(clean) - length + 1)
    }
    unary = {
        letter * length
        for letter, maximum in [("0", max(s, a, t)), ("1", b + 1)]
        for length in range(2, maximum + 1, 2)
    }
    return clean, mixed, unary


def short_families(a, b):
    even_length = b + b % 2
    palindromes = {"0" * k + "1" * even_length + "0" * k for k in range(1, a + 1)}
    core = "0" * a + "1" * (b + 1) + "0" * a
    crossing = {
        "1" * x + core + "1" * (x if b % 2 else x - 1)
        for x in range(1, b + 1)
    }
    return palindromes, crossing


def check(parameters):
    m, j, a, b, s, t = parameters
    word = make_word(*parameters)
    clean, mixed, unary = old_families(*parameters)
    q = max(j - 1, m - j)
    counted = mixed | unary
    require(clean in word, parameters, "intact periodic block missing")
    expected_mixed = ((q - 1) // 2) * (a + b) + int(q % 2 == 0)
    require(len(mixed) == expected_mixed, parameters, "periodic count mismatch")
    require(mixed.isdisjoint(unary), parameters, "periodic and unary families intersect")
    if 1 < j < m:
        palindromes, crossing = short_families(a, b)
        require(len(palindromes) == a and len(crossing) == b, parameters, "short family count mismatch")
        require(palindromes.isdisjoint(crossing), parameters, "short families intersect")
        new = palindromes | crossing
        require(counted.isdisjoint(new), parameters, "a short witness was already counted")
        counted.update(new)
    for factor in counted:
        require(factor in word and balanced(factor), parameters, f"invalid witness {factor}")
    margin = len(counted) - len(word) // 4
    require(margin >= 1, parameters, "witness count misses the stronger bound")
    return word, counted, margin


def all_abelian_squares(word):
    # Keep the full strings, so that a factor at several offsets is counted once.
    # Unlike the witness check, compare sorted halves for every possible interval.
    return {
        word[start:start + 2 * half]
        for start in range(len(word))
        for half in range(1, (len(word) - start) // 2 + 1)
        if sorted(word[start:start + half]) == sorted(word[start + half:start + 2 * half])
    }


def main():
    ends = (1, 2, 4, 7)
    total = 0
    interior = 0
    worst_margin = None
    for interior_only in (True, False):
        # Try to refute the new lemma on every interior tuple before checking endpoints.
        for m in range(4, 16):
            positions = range(2, m) if interior_only else (1, m)
            for j, a, b, s, t in product(positions, range(1, 7), range(1, 7), ends, ends):
                _, _, margin = check((m, j, a, b, s, t))
                total += 1
                if interior_only:
                    interior += 1
                worst_margin = margin if worst_margin is None else min(worst_margin, margin)
    print(f"m=4..15, all j, a,b=1..6, s,t in {ends}: "
          f"{interior} interior and {total - interior} endpoint tuples checked; "
          f"minimum witness count minus floor(n/4) = {worst_margin}")

    direct = 0
    for m in range(4, 9):
        for j, a, b, s, t in product(range(1, m + 1), range(1, 4), range(1, 4), (1, 3), (1, 3)):
            parameters = (m, j, a, b, s, t)
            word, witnesses, _ = check(parameters)
            actual = all_abelian_squares(word)
            require(witnesses <= actual, parameters, "full enumeration misses a proposed witness")
            require(len(actual) >= len(word) // 4 + 1, parameters, "full enumeration misses the bound")
            direct += 1
    print(f"m=4..8, all j, a,b=1..3, s,t in (1, 3): "
          f"all intervals independently tested on {direct} tuples")


if __name__ == "__main__":
    main()
