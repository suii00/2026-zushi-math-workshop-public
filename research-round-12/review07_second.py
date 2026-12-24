"""Independent direct-factor audit of verification-07.md.

This enumerates actual distinct factor strings. It does not use the
classification or the verifier in verify07_unequal.py.
"""


def abelian_squares(word):
    ones = [0]
    for char in word:
        ones.append(ones[-1] + (char == "1"))
    found = set()
    for start in range(len(word)):
        for half in range(1, (len(word) - start) // 2 + 1):
            left_ones = ones[start + half] - ones[start]
            right_ones = ones[start + 2 * half] - ones[start + half]
            if left_ones == right_ones:
                found.add(word[start:start + 2 * half])
    return found


def short_factor(run):
    return ("1" if run % 2 == 0 else "01") + "0" * run + "1"


def main():
    total = odd_exact = even_short = 0
    for a in range(1, 21):
        for b in range(1, 21):
            for d in range(3, 20):
                word = "01" + "0" * a + "1" * d + "0" * b + "10"
                found = abelian_squares(word)
                assert len(found) >= len(word) // 4 + 3, (a, b, d)
                total += 1
                if d % 2:
                    m = max(a, b)
                    epsilon = 0 if a == b and a % 2 == 0 else 1
                    expected = m // 2 + d // 2 + 3 + epsilon
                    assert len(found) == expected, (a, b, d)
                    odd_exact += 1
                elif min(a, b) == 1:
                    chosen = (
                        short_factor(a),
                        short_factor(b)[::-1],
                        "0" + "1" * d + "0",
                    )
                    assert len(set(chosen)) == 3, (a, b, d)
                    assert set(chosen) <= found, (a, b, d)
                    even_short += 1
    print("all lower bounds checked:", total)
    print("odd-d exact formula checked:", odd_exact)
    print("even-d, min(a,b)=1 distinct triples checked:", even_short)


if __name__ == "__main__":
    main()
