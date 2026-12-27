"""Smaller checks of the extension argument and the six-heap implications."""

from pathlib import Path
import runpy


def peak(i, t):
    return i+t+1 if i & 1 or t & 1 or not i & t else i+t-1-(0 if (i-2) & t else t & -t)


def mex_check():
    width = 128
    prev = [0]*width
    tested = 0
    for base in range(0, 16640, width):
        for t in range(width):
            column = 0
            for i in range(width):
                nim = 1 << (i ^ t)
                bits = prev[i] | column | nim
                mex = (bits+1) & ~bits
                prev[i] |= mex | nim
                column |= mex | nim
                if base >= 16384 and t <= 7 and i >= 32-t:
                    assert mex.bit_length()-1 == peak(i, t)
                    tested += 1
        prev = [v >> width for v in prev]
    print('small strip', tested)


def six_check():
    # A smaller instance. The odd-row theorem is not used to infer an
    # onset here. Directly check the positions through the upper bound.
    root = Path(__file__).resolve().parents[2]
    solve = runpy.run_path(str(root/'research-round-26/simplicial/tail.py'))
    cap = 80
    solve['complete'].__globals__['CAP'] = cap
    state = [solve['EMPTY']]*(cap+6)
    yes = no = exact = 0
    for h in range(16640):
        left = [state[1][i] for i in solve['SWAP']]
        for d in range(cap+4):
            up = state[d+1]
            q = solve['complete'](up, left)
            left = [a | b for a, b in zip(left, q)]
            state[d] = [a | b for a, b in zip(up, q)]
            a = h % 128
            if h < 16384 or a > 7 or d < 32 or d >= 64:
                continue
            if not (a ^ d) & 1 and a != 4:
                assert not (q[5] | q[6])
                yes += 1
            if not d & 1 and a < 2*(d & -d):
                hit = bool((q[5] | q[6]) & (1 << d))
                assert hit == bool(a & 1 and a > (d & -d))
                if hit:
                    assert not q[7]
                    no += 1
                exact += 1
    print('small six yes, exact, no', yes, exact, no)


if __name__ == '__main__':
    mex_check()
    six_check()
