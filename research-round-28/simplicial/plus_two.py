"""Direct SG, all small boundaries, and the original six-pile recurrence."""
from pathlib import Path
from random import Random
import sys

from moving import direct

sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "research-round-26" / "simplicial"))
import tail


def prediction(l, k):
    b = l+2
    word = [b+1]*(2*l)
    for r in range(2, l, 4):
        word[r] = l-1
    for r in range(l, 2*l, 2):
        word[r] = l+1 if k == 0 else l-1
    if k:
        word[l] = -1
    if k == 2:
        word[l+2] = -l-1
    return word


def check_rows():
    saved, out = direct()
    rng = Random(2252)
    count = 0
    for l in (4, 8, 16, 32, 64, 128):
        b = l+2
        pin = 1 << (b-1)
        full = pin-2
        seed = full & ~saved[b]
        k = seed.bit_count()
        assert k in (0, 1, 2)
        assert out[b] == prediction(l, k)*(768//(2*l))
        print("l branch", l, k)
        cases = (range(0, pin, 2) if l <= 16 else
                 [rng.randrange(pin) & full for _ in range(1000)]
                 + [seed, 0, 2]
                 + [y | (1 << j) for y in (0, 2) for j in range(3, l)])
        for phase in range(3):
            blocked = []
            for r in range(2*l):
                used = ({i ^ r for i in range(b+1)}
                        | {b ^ j for j in range(r+1)}
                        | {r+out[i][phase*2*l+r] for i in range(b)})
                blocked.append(sum(1 << j for j in used))
            for x in cases:
                y = x | pin
                for r, bad in enumerate(blocked):
                    y |= 1 << (r+b+1)
                    free = y & ~bad
                    y ^= free & -free
                y >>= 2*l
                assert y & pin
                y &= full
                assert y.bit_count() <= x.bit_count()
                if x & ((1 << l) | 4):
                    assert y.bit_count() < x.bit_count()
                if (x & ((1 << l)-8)).bit_count() >= 2:
                    assert y & (1 << l)
                if x.bit_count() == 1 and not x & ((1 << l) | 4):
                    assert y == 1 << (l-1)
                if x == 0:
                    assert y == 0
                count += 1
    print("checked boundaries", count)


def check_paths():
    cap, start, end = 66, 65536, 65792
    tail.CAP = cap
    state = [tail.EMPTY]*(cap+6)
    five = six = 0
    first = None
    for h in range(end):
        left = tuple(state[1][j] for j in tail.SWAP)
        for d in range(cap+4):
            up = state[d+1]
            q = tail.complete(up, left)
            left = tuple(a | z for a, z in zip(q, left))
            state[d] = tuple(a | z for a, z in zip(q, up))
            for l in (4, 8, 16, 32, 64):
                b = l+2
                if d > b:
                    continue
                forward = bool((q[6] >> b) & 1)
                backward = bool((q[5] >> b) & 1)
                expected = bool(d == b and h % 2 and h & b)
                if h < start:
                    if b == 66 and h == 8257 and d == 66:
                        assert expected and not forward and not backward
                    if h and first is None and (forward != expected or backward):
                        first = b, h, d, forward, backward, expected
                    continue
                assert forward == expected and not backward
                five += 2
                if d == b:
                    flag = bool(((q[5] | q[6] | q[7]) >> b) & 1) and not q[7]
                    assert flag == expected
                    six += 1
    print("paths and six", five, six)
    print("early b h d forward backward expected", first)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_rows()
    check_paths()
