"""Decode both compressed certificates and match every old branching queue."""
import gzip
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(path, width):
    raw = gzip.decompress(path.read_bytes())
    stop = raw.index(b"\n") + 1
    assert raw[:stop] == f"fifo-cuts-v1 {width} 1383\n".encode()
    at = stop
    while at < len(raw):
        stop = raw.index(b"\n", at)
        vertex, count = map(int, raw[at:stop].split())
        at = stop + 1
        last = 0
        for _ in range(count):
            value, shift = 0, 0
            while True:
                b = raw[at]
                at += 1
                value |= (b & 127) << shift
                if b < 128:
                    break
                shift += 7
            assert value > 0
            last += value
            length = last.bit_length() - 1
            assert length % 2 == 0 and 1 <= length // 2 <= width
            yield vertex, last


old = iter(read(HERE.parents[1] / "research-round-9/words/33b.delta.gz", 33))
new = read(HERE / "34b.delta.gz", 34)
target = next(old, None)
growth, levels = {}, [0] * 35
matches = 0
for key in new:
    if target == key:
        matches += 1
        target = next(old, None)
    else:
        assert target is None or key < target
        v, q = key
        growth[v] = growth.get(v, 0) + 1
        levels[(q.bit_length()-1)//2] += 1
assert target is None and matches == 2702910
print("width-33 queues all matched", matches, "new", sum(levels))
print("new counts by branch vertex", sorted(growth.items()))
print("new counts by queue length", [(n,v) for n,v in enumerate(levels) if v])
