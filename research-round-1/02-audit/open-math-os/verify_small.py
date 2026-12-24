#!/usr/bin/env python3
"""Independent legal-move DP and residual audit for the Lean five-state example.

The generated bit table is only a certificate: GaleFive.lean checks its full
legal-move recurrence again.  No XOR characterization is used here.
"""
from functools import lru_cache
from itertools import combinations, product
from hashlib import sha256
from pathlib import Path
import re

B = 11
BASE = B + 1
QS = list(combinations(range(1, 6), 4))
RS = list(product((0, 1), repeat=4))
REPRESENTATIVE_RS = ((0, 0, 1, 1), (0, 0, 0, 0),
                     (0, 0, 0, 1), (0, 0, 1, 0), (1, 0, 0, 1))

@lru_cache(maxsize=None)
def is_p(position):
    """P iff terminal or every legal one-pile reduction is N."""
    position = tuple(sorted(position))
    if sum(x > 0 for x in position) <= 1:
        return True
    for i, old in enumerate(position):
        for new in range(old):
            child = list(position)
            child[i] = new
            if is_p(tuple(child)):
                return False
    return True

def index(position):
    a, b, c, d = position
    return a + BASE * (b + BASE * (c + BASE * d))

def certificate_values():
    return [is_p((a, b, c, d))
            for d in range(BASE) for c in range(BASE)
            for b in range(BASE) for a in range(BASE)]

def hex_certificate(values):
    bits = sum(int(value) << i for i, value in enumerate(values))
    return f"{bits:0{(BASE**4 + 3)//4}x}"

def residual(r, q):
    return is_p(tuple(2 * q[i] + r[i] for i in range(4)))

def main():
    values = certificate_values()
    # Independently audit every unsorted labeled position and every legal move.
    for d in range(BASE):
        for c in range(BASE):
            for b in range(BASE):
                for a in range(BASE):
                    x = (a, b, c, d)
                    actual = values[index(x)]
                    terminal = sum(v > 0 for v in x) <= 1
                    p_children = [values[index(child)]
                                  for child in moves(x)]
                    expected = terminal or not any(p_children)
                    assert actual == expected, (x, actual, expected)

    signatures = {r: ''.join('1' if residual(r, q) else '0' for q in QS)
                  for r in RS}
    assert len(set(signatures.values())) == 5
    assert len({signatures[r] for r in REPRESENTATIVE_RS}) == 5
    print(f"box: 0..{B}, labeled positions: {BASE**4}")
    print(f"cached labeled entries: {is_p.cache_info().currsize}")
    print(f"w=1 prefixes: {len(RS)}, suffixes: {len(QS)}, distinct residuals: 5")
    for r in REPRESENTATIVE_RS:
        print(f"  r={r}: {signatures[r]}")
    print("q order:", QS)
    digest = sha256(bytes(values)).hexdigest()
    print("certificate byte digest:", digest)
    representatives3 = ((0, 0, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1))
    suffixes3 = (((0, 0, 1, 1), (1, 1, 1, 1)),
                 ((1, 1, 1, 1), (0, 0, 1, 1)))
    def decode_word(word):
        return tuple(sum(column[i] << k for k, column in enumerate(word))
                     for i in range(4))
    signatures3 = []
    for p in representatives3:
        outcomes = [is_p(decode_word((p,) + suffix)) for suffix in suffixes3]
        signatures3.append(''.join('P' if outcome else 'N' for outcome in outcomes))
    assert signatures3 == ['PP', 'NN', 'NP']
    print('kernel three-state representatives, signatures:', signatures3)
    for p in representatives3:
        print('  positions:', [decode_word((p,) + suffix) for suffix in suffixes3])

    text = hex_certificate(values)

    here = Path(__file__).resolve().parent
    lean = (here / "GaleFive.lean").read_text() if (here / "GaleFive.lean").exists() else ""
    if lean:
        match = re.search(r"def certificateBits : Nat := 0x([0-9a-f]+)", lean)
        assert match, "certificateBits not found in GaleFive.lean"
        assert match.group(1) == text, "Lean bit certificate differs from independent DP"
        print("Lean certificateBits: exact match")
    else:
        (here / ".scratch-certificate.hex").write_text(text + "\n")
        print("wrote .scratch-certificate.hex")

    def packed_certificate(bound):
        base = bound + 1
        vals = [is_p((a, b, c, d))
                for d in range(base) for c in range(base)
                for b in range(base) for a in range(base)]
        return f"{sum(int(v) << i for i, v in enumerate(vals)):0{(base**4 + 3)//4}x}"

    three = here / "GaleThree.lean"
    text7 = packed_certificate(7)
    if three.exists():
        match7 = re.search(r"def certificateBits7 : Nat := 0x([0-9a-f]+)", three.read_text())
        assert match7 and match7.group(1) == text7, "GaleThree certificate mismatch"
        print("GaleThree certificateBits7: exact match")
    else:
        (here / ".scratch-certificate7.hex").write_text(text7 + "\n")
        print("wrote .scratch-certificate7.hex")

def moves(x):
    a, b, c, d = x
    for i, old in enumerate(x):
        for new in range(old):
            child = [a, b, c, d]
            child[i] = new
            yield tuple(child)

if __name__ == "__main__":
    main()
