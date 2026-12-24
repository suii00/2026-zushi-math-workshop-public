"""Check the finite premises for two positive-heap slices of CN(6,2)."""
from itertools import product


def diagonal_cycle(caps, start, end):
    # Positions (a,b,c,u,e,v). Index each label by (a,b,c,e) and u-v.
    width = sum(caps) + 1
    keys = list(product(*(range(m + 1) for m in caps)))
    masks = [(1 << j) | (1 << ((j - 1) % 6)) for j in range(6)]
    sources = {}
    for key in keys:
        sources[key] = []
        for i, site in enumerate((0, 1, 2, 4)):
            if key[i]:
                lower = key[:i] + (key[i] - 1,) + key[i + 1:]
                sources[key].append((lower, masks[site]))

    size = 2 * width + 1
    # Virtual all-zero inputs at h=0 suppress reductions of a zero heap.
    previous = dict.fromkeys(keys, bytes(size))
    half = tuple(m // 2 for m in caps)
    samples = []
    for h in range(end + 1):
        current = {}
        for key in keys:
            row = bytearray(size)
            for lower, mask in sources[key]:
                row = bytearray(r | (s & mask) for r, s in zip(row, current[lower]))
            prev = previous[key]
            w = width
            row[w] = row[w] | (prev[w - 1] & masks[3]) | (prev[w + 1] & masks[5]) or 127
            for d in range(1, w + 1):
                i, j = w + d, w - d
                # At the boundary, the next larger difference has the same label.
                row[i] = row[i] | (row[i - 1] & masks[3]) | (prev[min(i + 1, 2*w)] & masks[5]) or 127
                row[j] = row[j] | (row[j + 1] & masks[5]) | (prev[max(j - 1, 0)] & masks[3]) or 127
            current[key] = bytes(row)
        samples.append((current[half], current[caps]))
        if h == start:
            first = current
        previous = current
    assert first == current
    print(f"{caps}: {len(keys) * size} labels agree at h={start},{end}")

    def losing(h, diff, scale):
        h *= scale
        if h >= end:
            h = start + (h - start) % (end - start)
        return samples[h][scale - 1][width + scale * diff] == 127

    return losing


def positive_slices():
    p = diagonal_cycle((2, 4, 2, 2), 23, 47)
    for h, d in product(range(47), range(-5, 6)):
        assert p(h, d, 1) == (abs(d) == 1 and h % 2 == 1)
        assert p(h, d, 2) == (abs(d) == 1 and (h == 1 or (h >= 20 and h % 12 == 8)))
    print("X=(1,2,1,u,1,v): both P-conditions verified")

    q = diagonal_cycle((2, 10, 2, 4), 122, 314)
    residues = {5, 11, 29, 43, 51, 53, 59, 77, 83, 85, 87, 91}
    for y in range(314):
        failure = q(y, 0, 2) and not q(y, 0, 1)
        assert failure == (y in {7, 21, 27} or (y >= 44 and y % 96 in residues))
    print("Y=(y,2,y,1,5,1): all failure indices verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    positive_slices()
