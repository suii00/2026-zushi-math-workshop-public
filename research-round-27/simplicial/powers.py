"""Check the path result against the independent six-heap recurrence."""
from pathlib import Path
import runpy


LIMIT = 2048
POWERS = [2, 4, 8, 16, 32, 64]


def three(p, h):
    q, r = divmod(h, 2*p)
    if p <= r < 2*p-1:
        return q*2*p + r-p+1
    return h+p+1


def collect():
    code = runpy.run_path(str(Path(__file__).resolve().parents[2] /
                              "research-round-26/simplicial/tail.py"))
    cap, width = code["CAP"], code["W"]
    assert cap >= max(POWERS)
    state = [code["EMPTY"]] * (width+2)
    g, path, t = {}, {}, {}
    for h in range(LIMIT):
        left = [state[1][m] for m in code["SWAP"]]
        for d in range(width+1):
            up = state[d+1]
            q = code["complete"](up, left)
            # 2 and 6 encode the three- and five-heap games; 1 and 5
            # encode the same games with the two free coordinates swapped.
            for m, table in [(2, g), (6, path)]:
                for j, x, y in [(m, h, h+d), (m-1, h+d, h)]:
                    if q[j] and x < LIMIT:
                        b = q[j].bit_length()-1
                        assert table.setdefault((b, x), y) == y
            if 2 <= d <= 7 and (h+1) % (1 << d) == 0:
                t[h, d] = code["observation"](q)[0]
            state[d] = [x | y for x, y in zip(up, q)]
            left = [x | y for x, y in zip(left, q)]
    return g, path, t


def main():
    g, path, t = collect()
    for p in POWERS:
        terminal = []
        for h in range(LIMIT):
            assert g[p, h] == three(p, h)
            if h == 0:
                candidate = p
            elif (h+1) % (2*p):
                candidate = None
            else:
                occupied = {path.get((b, h)) for b in range(p)}
                d = next(d for d in range(2, p+1) if h+d not in occupied)
                candidate = h+d
                terminal.append(d)
            assert path.get((p, h)) == candidate, (p, h)
        print("p", p, "first four gaps", *terminal[:4])
    # Other even endpoints at the ends of dyadic blocks.
    checks = 0
    for p in POWERS:
        for h in range(2*p-1, LIMIT, 2*p):
            for b in range(2, p+1, 2):
                assert (b, h) in path
                assert 2 <= path[b, h] - h <= b
                checks += 1
    assert path[8, 15] == 19 and t[15, 4] == 7
    print("even endpoints", checks)
    for (h, d), height in t.items():
        assert height <= (1 << (d-1))
    assert len(t) == sum(LIMIT >> d for d in range(2, 8))
    print("path rows", LIMIT*len(POWERS), "covered pairs", len(t))


if __name__ == "__main__":
    main()
