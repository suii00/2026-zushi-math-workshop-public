"""Independently check every move in the block formula, including the two exceptional n."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-15/pass"))
from subtraction import mex


def compute(n, blocks):
    width = 2*n
    steps = (1, width, width+1)
    normal, blocked, residual = [], [], []
    for y in range(blocks*width+1):
        past = [y-s for s in steps if s <= y]
        g = mex({normal[z] for z in past})
        normal.append(g)
        blocked.append(mex({blocked[z] for z in past} | ({g} if y else set())))
        residual.append(mex({residual[z] for z in past} | {g}))
    return normal,blocked,residual


def failures(values, steps, end):
    outcomes = [[], []]
    for y in range(end):
        if values[y] != mex({values[y-s] for s in steps if s <= y}):
            outcomes[0].append(y)
        if values[y] != mex({values[y+s] for s in steps}):
            outcomes[1].append(y)
    return outcomes


def repeated_window(rows, offset, period, length):
    return all(row[offset:offset+length] == row[offset+period:offset+period+length] for row in rows)


def main():
    for n in (1, 2):
        L = 2*n
        steps = (1,L,L+1)
        rows = compute(n, 30)
        start, period = (4,4) if n==1 else (19,8)
        # Same previous L+1 values of all tables imply identical subsequent recursive moves.
        assert repeated_window(rows, start, period, L+1)
        end = start + period + L+1
        assert all(rows[0][y] == mex({rows[0][y+s] for s in steps}) for y in range(end))
        bad = [failures(row,steps,end) for row in rows[1:]]
        last=max(max(v) for v in bad[0])
        assert last == (4 if n==1 else 19)
        assert all(max(v,default=-1)<last for v in bad[1])
        print("n",n,"preperiod/period",start,period,"last failure by [past,future]:",
              [[max(v,default=None) for v in table] for table in bad])
    for n in range(3,161):
        L=2*n
        steps=(1,L,L+1)
        rows=compute(n,16)
        assert repeated_window(rows,3*L+5,2*L,L+1)
        bad=[failures(row,steps,10*L) for row in rows[1:]]
        assert all(max(v)==3*L+4 for v in bad[0])
        assert all(max(v,default=-1)<3*L for v in bad[1])
        assert rows[1][3*L+4]==4
    print("independent normalized recurrence: both terminal rules, n=3..160, all thresholds agree")


if __name__=="__main__":
    main()
