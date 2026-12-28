"""Check the band of rows 2^j+t in small exact three- and six-pile tables."""
from pathlib import Path
import sys

from moving import direct
sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "research-round-26" / "simplicial"))
import tail


def offset(l, t, k, r):
    b = l+t
    if r % 2 or not (b & r):
        return b+1
    if r < l:
        return b-1-((t & -t) if not ((r-2) & t) else 0)
    a = r-l
    if not k or a % t:
        return b-1
    if a == 0:
        return -1
    if k == 2 and a == t:
        return -l-1
    return l-1


def rows():
    saved, out = direct()
    total = 0
    for l in (8, 16, 32, 64, 128):
        exceptions = []
        for t in range(2, l//2, 2):
            b = l+t
            active = {x for x in range(1, b+1) if not (saved[b] >> x) & 1}
            assert b-1 in active
            active.remove(b-1)
            k = len(active)
            if k:
                exceptions.append(t)
                assert t & (t-1) == 0
                assert active in ({l-1}, {l-1, t-1})
            for j, v in enumerate(out[b]):
                assert v == offset(l, t, k, j % (2*l))
                total += 1
        assert len(exceptions) <= 1
        print("L extra", l, exceptions)
    assert out[48][16] != offset(32, 16, 0, 16) or any(
        out[48][r] != 49 for r in range(1, 64, 2))
    print("SG entries", total)


def paths():
    cap, start, end = 94, 65536, 65792
    tail.CAP = cap
    state = [tail.EMPTY]*(cap+6)
    five = six = 0
    mask = sum(1 << (l+t) for l in (8, 16, 32, 64) for t in range(2, l//2, 2))
    for h in range(end):
        left = tuple(state[1][j] for j in tail.SWAP)
        for d in range(cap+4):
            up = state[d+1]
            q = tail.complete(up, left)
            left = tuple(a | z for a, z in zip(q, left))
            state[d] = tuple(a | z for a, z in zip(q, up))
            if h < start or d > cap:
                continue
            wanted = (1 << d) & mask if h % 2 and h & d else 0
            assert q[6] & mask == wanted and not q[5] & mask
            five += 2*mask.bit_count()
            if (1 << d) & mask:
                flag = bool(((q[5] | q[6] | q[7]) >> d) & 1) and not q[7]
                assert flag == bool(wanted)
                six += 1
    print("path and sign entries", five, six)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows()
    paths()
