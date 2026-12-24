"""Reproduce the growing-alphabet example in words.md using exact prefix counts."""
from itertools import accumulate


def check(s):
    p = 2 * s
    a, b = list(range(s)), list(range(s, p))
    word = []
    for i in range(p):
        j, k = i % s, (i + i // s) % s
        block = a[j:] + a[:j] + b[k:] + b[:k]
        block[s - 1], block[s] = block[s], block[s - 1]
        word.extend(block)
    n = len(word)
    pref = list(accumulate(((2 * n + 1) ** x for x in word), initial=0))
    squares = set()
    for start in range(n):
        for h in range(1, (n - start) // 2 + 1):
            match = pref[start] + pref[start + 2 * h] == 2 * pref[start + h]
            assert match == (start % p == h % p == 0)
            if match:
                squares.add(tuple(word[start:start + 2 * h]))
    assert len(squares) == s * s == n // 4


for size in range(3, 15):
    check(size)
print("s=3..14: all cuts and distinct counts verified")
