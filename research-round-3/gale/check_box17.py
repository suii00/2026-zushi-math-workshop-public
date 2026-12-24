"""Verify the 23 prefixes and 253 shared continuations against Gale's legal moves."""

import json
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from zipfile import ZipFile


def losing_table(bound):
    # Decreasing one heap and re-sorting strictly lowers the sorted tuple
    # lexicographically, so each successor has already been evaluated.
    table = {}
    for heaps in combinations_with_replacement(range(bound + 1), 4):
        if heaps[2] == 0:
            table[heaps] = True
            continue
        successors = (
            tuple(sorted((*heaps[:i], smaller, *heaps[i + 1:])))
            for i, heap in enumerate(heaps)
            for smaller in range(heap)
        )
        table[heaps] = not any(table[child] for child in successors)
    return table


def completed_position(prefix, suffix, bound):
    width, low = prefix
    assert type(width) is int and width >= 0
    assert len(low) == len(suffix) == 4
    assert all(type(r) is int and 0 <= r < 2**width for r in low)
    assert all(type(q) is int and q >= 0 for q in suffix)
    heaps = tuple(r + (q << width) for r, q in zip(low, suffix))
    assert 0 < heaps[0] <= heaps[1] <= heaps[2] <= heaps[3] <= bound
    # The all-zero suffix is the empty word. Empty suffixes require the
    # last column of the prefix itself to be nonzero.
    assert heaps[-1].bit_length() == width + max(suffix).bit_length()
    return heaps


def decode_columns(columns):
    assert all(len(column) == 4 and all(type(b) is int and b in (0, 1) for b in column)
               for column in columns)
    return tuple(sum(column[i] << j for j, column in enumerate(columns)) for i in range(4))


def check_pairs(label, prefixes, witnesses, table, bound):
    assert len(prefixes) == len({(w, tuple(low)) for w, low in prefixes}) == 23
    remaining = set(combinations(range(len(prefixes)), 2))
    for i, j, suffix in witnesses:
        remaining.remove(tuple(sorted((i, j))))
        left = completed_position(prefixes[i], suffix, bound)
        right = completed_position(prefixes[j], suffix, bound)
        assert table[left] != table[right]
    assert not remaining
    pairs = len(witnesses)
    print(f"{label}: prefixes={len(prefixes)} pairs={pairs} normalized completed words checked={2 * pairs}")


def main():
    bound = 17
    table = losing_table(bound)
    print(f"legal moves checked on {len(table)} sorted positions with coordinates 0..{bound}")
    local = json.loads(Path(__file__).with_name("box17-witnesses.json").read_text())
    check_pairs("local", local["prefixes"], local["witnesses"], table, bound)
    with ZipFile(Path(__file__).with_name("gale-round3-final.zip")) as archive:
        data = json.loads(archive.read(
            "lean/problem02-gale-lower-bound/round3/twentythree/twentythree-data.json"))
    prefixes = [(len(word), decode_columns(word)) for word in data["prefixes"]]
    witnesses = []
    for witness in data["witnesses"]:
        word = witness["suffix"]
        suffix = decode_columns(word)
        # Reject a trailing zero column even when it decodes to the same integer.
        assert len(word) == max(suffix).bit_length()
        witnesses.append((witness["i"], witness["j"], suffix))
    check_pairs("Open Math OS archive", prefixes, witnesses, table, bound)


if __name__ == "__main__":
    main()
