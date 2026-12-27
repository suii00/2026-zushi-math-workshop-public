"""Independent finite checks of power heights in the six-heap recurrence."""
from pathlib import Path
import runpy


def collect(end):
    tail = Path(__file__).resolve().parents[2] / "research-round-26/simplicial/tail.py"
    code = runpy.run_path(str(tail))
    cap, width = code["CAP"], code["W"]
    powers = (2, 4, 8, 16, 32, 64)
    assert max(powers) <= cap
    state = [code["EMPTY"]] * (width+2)
    records, partners, wvalue = {}, {}, {}
    for x in range(end+cap+1):
        left = [state[1][m] for m in code["SWAP"]]
        for d in range(width+1):
            up = state[d+1]
            q = code["complete"](up, left)
            y = x+d
            # Bit p is set for the five-heap targets of moves preserving p.
            direct = q[3] | up[3] | left[3] | q[5] | q[6] | up[5] | left[6]
            choices = q[5] | q[6] | q[7]
            t = (choices & -choices).bit_length()-1 if choices else cap+1
            if 0 < d <= max(powers) and x < end:
                records[x, y] = (direct, t, q[7].bit_length()-1)
                w = q[1] | q[2] | q[3]
                wvalue[x, y] = (w & -w).bit_length()-1 if w else cap+1
            if q[7]:
                b = q[7].bit_length()-1
                if b in powers:
                    assert (x, b) not in partners and (y, b) not in partners
                    partners[x, b] = y
                    partners[y, b] = x
            if q[3]:
                b = q[3].bit_length()-1
                if b in powers:
                    assert x // b == y // b and not x & b
                    assert x != y
            left = [s | a for s, a in zip(left, q)]
            state[d] = [s | a for s, a in zip(up, q)]
    return powers, records, partners, wvalue


def main():
    end = 4096
    powers, records, partner, wvalue = collect(end)
    marks = [0, 0, 0, 0, 0]
    for p in powers:
        for x in range(1, end):
            if x & p and (x+1) % (2*p):
                assert (x, p) in partner
                marks[0] += 1
                for d in range(1, p+1):
                    y = x+d
                    direct, t, f = records[x, y]
                    assert not (direct >> p) & 1
                    marks[1] += 1
                    if t >= p:
                        covered = (partner[x, p] < y or partner.get((y, p), x) < x)
                        assert (t == p) == (f == p) == (not covered)
                        marks[2] += 1
        for c in range(2*p, end-p+1, 2*p):
            for b in range(1, p):
                limit = (1 << b.bit_length()) * (1 << max(0, 2*b-4))
                if p < limit:
                    break
                for a in range(b):
                    assert wvalue[c+a, c+b] <= limit
                    marks[3] += 1
                    if p > limit:
                        assert not records[c+a, c+b][0] >> p & 1
                        marks[4] += 1

    print("upper vertices, pairs, pending, lower W, lower pairs", *marks)
    x, y = 569, 577
    assert records[x, y][1:] == (39, 39)
    for p in (8, 16, 32):
        assert not records[x, y][0] >> p & 1
        print("pair", x, y, "power", p, "partners",
              partner.get((x, p)), partner.get((y, p)))
    assert records[7, 10][0] & (1 << 4)
    print("terminal exception", 7, 10, 4)


if __name__ == "__main__":
    main()
