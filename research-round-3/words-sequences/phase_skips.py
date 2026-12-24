"""Longest identical reads that never align in phase, with bounded skips per read."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-1' / '05-08'))
from width_graph import SEEDS


def contexts(seed, bound):
    images = [bytes((a + int(d)) % 4 for d in seed) for a in range(4)]
    width = len(seed)
    pairs = {(a, b) for image in images for a, b in zip(image, image[1:])}
    while True:
        ext = pairs | {(images[a][-1], images[b][0]) for a, b in pairs}
        if ext == pairs:
            break
        pairs = ext
    triples = {word[i:i+3] for a, b in pairs for word in [images[a] + images[b]]
               for i in range(len(word)-2)}
    assert width + bound - 1 <= 3 * width
    return sorted({(i, block[i:i+bound]) for t in triples
                   for block in [b''.join(images[a] for a in t)] for i in range(width)})


def solve(seed, budget):
    width = len(seed)
    # A pair of contiguous, phase-misaligned segments has at most 9 matches.
    # There are at most 2*budget breaks. One more character tests exhaustion.
    bound = 9 * (2 * budget + 1) + budget + 1
    windows = contexts(seed, bound)
    best, witness = 0, None
    # Simultaneous alphabet shifts preserve the entire language and the phases.
    initial = [(off, w) for off, w in windows if w[0] == 0]
    for (a, x), (b, y) in product(initial, repeat=2):
        if a == b:
            continue

        @lru_cache(None)
        def longest(i, j, left, right):
            if i >= len(x) or j >= len(y) or x[i] != y[j] or (a + i - b - j) % width == 0:
                return ()
            choices = (longest(i+1+di, j+1+dj, left-di, right-dj)
                       for di in range(left+1) for dj in range(right+1))
            return ((i,j),) + max(choices, key=len)

        path = longest(0, 0, budget, budget)
        if len(path) > best:
            best = len(path)
            witness = (a,b, ''.join(str(n) for n in x[:1+path[-1][0]]),
                        ''.join(str(n) for n in y[:1+path[-1][1]]), path)
        longest.cache_clear()
    print(f'width={width}, skips per read={budget}, maximum={best}, witness={witness}')
    return best


if __name__ == '__main__':
    for seed in SEEDS:
        for skips in range(3):
            solve(seed, skips)
