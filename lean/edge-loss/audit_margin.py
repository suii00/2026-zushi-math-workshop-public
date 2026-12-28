"""Compare normal, full and per-skip runs of check_margin.cpp for Margin and ChargeSides."""
from pathlib import Path
import argparse
import re


STEP = re.compile(r"step (\d+) states (\d+) products (\d+) cached (\d+) load (\d+)")
FREE = "free rounds 12 inputs 2852824 states 1912 maximum mass 12"
LAST = "retained products checked directly 95368"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path, *, full=False, witnesses=False):
    lines = path.read_text(encoding="ascii").splitlines()
    require(lines and lines[-1] == LAST, f"{path}: missing final check")
    lines.pop()
    counts = None
    if witnesses:
        match = re.fullmatch(r"witnesses (\d+) (\d+)", lines.pop())
        require(match, f"{path}: missing witness counts")
        counts = tuple(map(int, match.groups()))
    require(lines.count(FREE) == 1, f"{path}: first closure")
    start = lines.index(FREE)+1
    prefix = lines[:start]
    require([int(s.split()[1]) for s in prefix if s.startswith("inputs ")] ==
            [542591, 809685, 7062996, 26111147, 37572704, 51323279],
            f"{path}: basic tables")
    peak = 226
    # Earlier charge runs did not yet print the two separate restart bounds.
    if lines[start:start+1] in (["side maximum 11"], ["side maximum 11 base 32 reset 53"]):
        peak = 108
        prefix.append("side maximum 11")
        start += 1
    require(len(lines)-start == 57, f"{path}: expected 57 steps")
    require(not any(line.startswith(("step ", "witnesses ", "retained ")) for line in prefix),
            f"{path}: unexpected earlier results")
    rows = []
    prev = skipped = high = 0
    for i, line in enumerate(lines[start:], 1):
        match = STEP.fullmatch(line)
        require(match, f"{path}: malformed step {i}")
        step, size, products, cached, load = map(int, match.groups())
        require(step == i and (size == 0) == (i == 57), f"{path}: termination at {i}")
        require(products >= prev and cached >= skipped and high <= load <= peak,
                f"{path}: cumulative counts at {i}")
        require(not full or cached == 0, f"{path}: reuse in full run at {i}")
        rows.append((size, products+cached, load, cached))
        prev, skipped, high = products, cached, load
    require(rows[-1][:3] == (0, 144388474, peak), f"{path}: final totals")
    require(full or skipped > 0, f"{path}: no proposed skips")
    if counts is not None:
        require(sum(counts) == skipped, f"{path}: incomplete witness accounting")
    return prefix, rows, skipped, counts


def compare(normal, full, witnessed):
    prefix, rows, skips, _ = read(normal)
    for path, exhaustive in [(full, True), (witnessed, False)]:
        before, other, skipped, counts = read(path, full=exhaustive, witnesses=not exhaustive)
        require(prefix == before, f"{path}: different first closure")
        for i, (a, b) in enumerate(zip(rows, other, strict=True), 1):
            require(a[:3] == b[:3], f"{path}: step {i} differs: {a} vs {b}")
            if not exhaustive:
                require(a[3] == b[3], f"{path}: different skip count at {i}")
        if counts is not None:
            print("verified skips", skipped, "paid", counts[0], "returned", counts[1])
    print("steps", len(rows), "total inputs", rows[-1][1], "peak load", rows[-1][2])
    print("normal products", rows[-1][1]-skips, "normal skips", skips)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("normal", "full", "witnessed"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    compare(args.normal, args.full, args.witnessed)
