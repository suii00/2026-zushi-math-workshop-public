"""Replay ordered suffix bits on a game-DP table produced independently by round 9."""
from array import array
from collections import defaultdict
import gzip
from pathlib import Path
import sys


def response(table, head, width):
    # Concatenate digits to each of the three original coordinate positions.
    a, b, c = (v * width for v in head)
    answer = 0
    for i in range(width):
        base = (a + i) * 2048 + b
        for j in range(width):
            z = table[base + j] - c
            if 0 <= z < width:
                slot = ((width**2 - 1) - i*width - j)*width + z
                answer |= 1 << slot
    return answer


def main():
    table = array('H', Path(sys.argv[1]).read_bytes())
    if sys.byteorder == 'big':
        table.byteswap()
    assert len(table) == 2048**2
    batches = {}
    masks = defaultdict(set)
    cert = Path(__file__).with_name('cube-witnesses.tsv.gz')
    with gzip.open(cert, 'rt') as source:
        for line in source:
            owner, word, expected = line.split()
            prefix = int(word)
            head = prefix >> 16, prefix >> 8 & 255, prefix & 255
            assert max(head) < 128
            full_short = tuple(response(table, head, w) for w in (1,2,4,8))
            assert batches.setdefault(owner, full_short) == full_short
            wide = response(table, head, 16)
            assert wide == int(expected,16) and wide not in masks[owner]
            masks[owner].add(wide)
    assert len(set(batches.values())) == len(batches)
    new = sum(map(len,masks.values()))
    print('raw 0..3 digit response vectors',len(batches),'distinct 4 digit representatives',new)
    print('fourth-round baseline + new - maximum overlap',137116+new-len(batches))
    print('fixed suffix (15,15,0) on heads (0,0,2) and (3,10,13):',
          table[15*2048+15] == 32,table[63*2048+175] == 208)


if __name__ == '__main__':
    main()
