"""Independent finite check of the seven-run theorem in verification-07.md.

The proof covers unbounded parameters; this script checks boundary cases and
the explicit factor witnesses against direct enumeration of distinct factors.
"""

from itertools import product


def word(a: int, b: int, d: int) -> str:
    return "01" + "0" * a + "1" * d + "0" * b + "10"


def abelian_squares(w: str) -> set[str]:
    result: set[str] = set()
    prefix = [0]
    for letter in w:
        prefix.append(prefix[-1] + (letter == "1"))
    for half in range(1, len(w) // 2 + 1):
        for start in range(len(w) - 2 * half + 1):
            if prefix[start] + prefix[start + 2 * half] == 2 * prefix[start + half]:
                result.add(w[start : start + 2 * half])
    return result


def witnesses(a: int, b: int, d: int) -> set[str]:
    m, s = max(a, b), min(a, b)
    factors = {"0" * (2 * j) for j in range(1, m // 2 + 1)}
    factors.update("1" * (2 * j) for j in range(1, d // 2 + 1))

    def one_outer(length: int) -> str:
        return ("0" if length % 2 else "") + "1" + "0" * length + "1"

    factors.add(one_outer(a))
    if d % 2 == 0:
        factors.add(one_outer(b)[::-1])
        factors.update("0" * j + "1" * d + "0" * j for j in range(1, s + 1))
    else:
        factors.add(one_outer(b)[::-1])
        if a <= b:
            q1 = "1" + "0" * a + "1" * d + "0" * a
            q2 = (
                ("0" + "1" + "0" * a + "1" * d + "0" * (a + 1))
                if a < b
                else q1[::-1]
            )
        else:
            q1 = ("1" + "0" * b + "1" * d + "0" * b)[::-1]
            q2 = ("0" + "1" + "0" * b + "1" * d + "0" * (b + 1))[::-1]
        factors.update((q1, q2))
    return factors


def main() -> None:
    checked = 0
    odd_exact = 0
    minimum_margin = None
    for a, b, d in product(range(1, 31), range(1, 31), range(3, 16)):
        w = word(a, b, d)
        actual = abelian_squares(w)
        constructed = witnesses(a, b, d)
        assert constructed <= actual, (a, b, d, constructed - actual)
        target = len(w) // 4 + 3
        assert len(constructed) >= target, (a, b, d, len(constructed), target)
        assert len(actual) >= target, (a, b, d, len(actual), target)
        margin = len(actual) - target
        minimum_margin = margin if minimum_margin is None else min(minimum_margin, margin)
        if d % 2:
            expected = m_half(a, b) + d // 2 + 3 + int(a != b or a % 2 == 1)
            assert len(actual) == expected, (a, b, d, len(actual), expected)
            odd_exact += 1
        checked += 1
    print(
        f"checked {checked} words (a,b=1..30, d=3..15); "
        f"odd-d exact counts: {odd_exact}; minimum lower-bound margin: {minimum_margin}"
    )


def m_half(a: int, b: int) -> int:
    return max(a, b) // 2


if __name__ == "__main__":
    main()
