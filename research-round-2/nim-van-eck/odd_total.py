"""Find the first odd-total P-positions of CN(6,2), and check one locally."""
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "problems/01-circular-nim"))
from cn62 import is_p, moves, positions_with_total


def orbit(x):
    return {p[k:] + p[:k] for p in (x, x[::-1]) for k in range(6)}


def distinct_moves(x):
    # Choose precisely which heaps decrease: one heap or two cyclic neighbors.
    for i in range(6):
        j = (i + 1) % 6
        for a in range(x[i]):
            y = list(x)
            y[i] = a
            yield tuple(y)
            for b in range(x[j]):
                y[j] = b
                yield tuple(y)


@lru_cache(None)
def grundy(x):
    options = {grundy(y) for y in distinct_moves(x)}
    return next(g for g in range(len(options) + 1) if g not in options)


def main():
    for n in range(1, 20, 2):
        cold = {p for p in positions_with_total(n) if is_p(p)}
        print(f"total={n}: losing={len(cold)}")
        if n < 19:
            assert not cold
            continue
        representatives = sorted({min(orbit(p)) for p in cold})
        for p in representatives:
            assert orbit(p) <= cold and grundy(p) == 0
            print(p, "orbit size", len(orbit(p)))
        assert len(cold) == 48
        witness = representatives[0]
        options = set(distinct_moves(witness))
        assert options == set(moves(witness))
        assert all(any(grundy(reply) == 0 for reply in distinct_moves(y)) for y in options)
        print("witness", witness, "legal options", len(options),
              "option SGs", sorted({grundy(q) for q in options}))


if __name__ == "__main__":
    main()
