"""Prepare the carrier rank checks and resolve the possible central ranks (Python 3.10+)."""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

from audit_low_usefulness import LINES, OLD, OLD_SET, ON, RICH, cross, side
from collinear_all_sizes15 import can_cover, carrier_catalogue, position
from four_triples import primitive
from rotating_extension import rotate


def bits(indices):
    return sum(1 << i for i in indices)


def orientation(axis):
    direction = (axis[1], -axis[0], 0)
    return max(direction, tuple(-v for v in direction))


def retained_masks(deleted):
    turn = [OLD.index(rotate(p)) for p in OLD]
    complete = (1 << len(OLD)) - 1
    # Use the smaller tuple for faster generation. Both choices pick one
    # representative per orbit; the coordinates of a representative can differ.
    use_deletions = deleted <= 9
    count = deleted if use_deletions else len(OLD) - deleted
    for choice in combinations(range(len(OLD)), count):
        second = tuple(sorted(turn[i] for i in choice))
        third = tuple(sorted(turn[i] for i in second))
        if choice == min(choice, second, third):
            yield (complete ^ bits(choice)) if use_deletions else bits(choice)


def generate(directory, first, last):
    directory.mkdir(exist_ok=True, parents=True)
    for k in range(first, last + 1):
        with (directory / f"retained-{k}").open("w") as out:
            for mask in retained_masks(k):
                print(mask, file=out)
    with (directory / "geometry").open("w") as out:
        print(len(OLD), len(RICH), file=out)
        for i in RICH:
            pos = bits(j for j, p in enumerate(OLD) if side(LINES[i], p) > 0)
            print(pos, len(ON[i]), *ON[i], file=out)
        for axis in sorted(carrier_catalogue()):
            direction = orientation(axis)
            rows = []
            for ix, i in enumerate(RICH):
                line = LINES[i]
                x = cross(axis, line)
                if x is None or not x[2] or x in OLD_SET:
                    continue
                rank = sum(position(OLD[j]) < position(x) for j in ON[i])
                rows.append((position(x), ix, rank, side(line, direction)))
            groups = {p: n for n, p in enumerate(sorted({r[0] for r in rows}))}
            entries = [(groups[p], i, r, s) for p, i, r, s in sorted(rows)]
            pos = bits(j for j, p in enumerate(OLD) if side(axis, p) > 0)
            on = bits(j for j, p in enumerate(OLD) if not side(axis, p))
            print(
                *axis,
                pos,
                on,
                len(entries),
                *(v for entry in entries for v in entry),
                file=out,
            )


class Carrier:
    def __init__(self, axis, keep):
        self.keep = keep
        base = [p for j, p in enumerate(OLD) if keep & (1 << j)]
        self.size = len(base)
        self.delta = abs(sum(side(axis, p) for p in base))
        axial = {position(p): j for j, p in enumerate(OLD) if not side(axis, p)}
        self.on = sum(bool(keep & (1 << j)) for j in axial.values())
        self.hard = keep
        direction = orientation(axis)
        anchor = (
            primitive((-axis[2], 0, axis[0]))
            if axis[0]
            else primitive((0, -axis[2], axis[1]))
        )
        events = {p: [] for p in axial}
        self.parallel = []
        for i in RICH:
            line = LINES[i]
            order = tuple(j for j in ON[i] if keep & (1 << j))
            if len(order) >= 4:
                self.hard &= ~bits((order[0], order[-1]))
            x = cross(axis, line)
            if x is None:
                continue
            score = sum(side(line, p) for p in base)
            if not x[2]:
                self.parallel.append((score, side(line, anchor), order))
                continue
            p = position(x)
            before = sum(position(OLD[j]) < p for j in order)
            events.setdefault(p, []).append(
                (score, side(line, direction), order, before)
            )
        self.off_hard = self.hard & ~bits(axial.values())
        self.events = [(axial.get(p), hits) for p, hits in sorted(events.items())]

    def central_ranks(self, odd):
        """Give the central additions that cannot use the carrier their own pivot bits."""
        options = []
        for old_id, hits in self.events:
            if old_id is not None:
                continue
            row = Counter()
            for score, direction, order, rank in hits:
                size = len(order)
                for u in range(-self.size, self.size + 1):
                    if u % 2 != (odd + self.size + 1) % 2:
                        continue
                    diff = abs(score - direction * u)
                    if diff < 2 + odd:
                        continue
                    required = diff + 1 - odd
                    mask = (
                        bits(
                            j
                            for k, j in enumerate(order)
                            if abs(2 * (k + (k >= rank)) - size) >= required
                        )
                        & self.off_hard
                    )
                    if abs(2 * rank - size) >= required:
                        mask |= 1 << (2 * len(OLD) + 1 + u)
                    if mask:
                        row[u] |= mask
            if row:
                options.append(row)
        for count in range((odd + self.size) % 2, self.size + 2, 2):
            central = bits(
                2 * len(OLD) + 1 + u
                for u in range(1 - count, count, 2)
                if abs(u) + self.on < self.delta + 1 - odd
            )
            entries = [
                {u: m for u, m in row.items() if abs(u) < count} for row in options
            ]
            if can_cover(entries, self.off_hard | central) == "ordered cover":
                yield count

    def permits_rotations(self, count, odd):
        """Check every pivot and each surviving original rich line, including parallel lines."""
        target = 2 + odd
        if self.delta < target:
            return False

        def on_axis(rank):
            return abs(2 * rank + 1 - count - self.on) >= self.delta + 1 - odd

        def open_interval(state, old_before):
            expanded = set(state)
            for used, mask in state:
                for j in range(used, count):
                    if not on_axis(j + old_before):
                        break
                    expanded.add((j + 1, mask))
            return expanded

        covered = 0
        for score, sign, order in self.parallel:
            diff = abs(score + sign * count)
            if len(order) >= 2 and diff < target:
                return False
            covered |= bits(
                p
                for j, p in enumerate(order)
                if diff >= target and abs(2 * j + 1 - len(order)) >= diff + 1 - odd
            )
        state = {(0, covered)}
        old_before = 0
        for axial, hits in self.events:
            following = set()
            for used, mask in open_interval(state, old_before):
                axis_witness = on_axis(used + old_before)
                if axial is not None and self.keep & (1 << axial) and axis_witness:
                    mask |= 1 << axial
                for occupied in (0, 1):
                    if occupied and (axial is not None or used == count):
                        continue
                    new_witness = not occupied or axis_witness
                    covered = mask
                    for score, sign, order, rank in hits:
                        diff = abs(score - sign * (2 * used + occupied - count))
                        size = len(order) + occupied
                        if size >= 2 and diff < target:
                            break
                        if diff < target:
                            continue
                        needed = diff + 1 - odd
                        if occupied and abs(2 * rank + 1 - size) >= needed:
                            new_witness = True
                        covered |= bits(
                            p
                            for j, p in enumerate(order)
                            if abs(2 * (j + occupied * (j >= rank)) + 1 - size)
                            >= needed
                        )
                    else:
                        if new_witness:
                            following.add((used + occupied, covered))
            if not following:
                return False
            state = following
            if axial is not None and self.keep & (1 << axial):
                old_before += 1
        return (count, self.keep) in open_interval(state, old_before)


def resolve(directory, k):
    totals = Counter()
    with (
        (directory / f"survivors-{k}").open() as source,
        (directory / f"remaining-{k}").open("w") as out,
    ):
        for row in source:
            keep, odd, *axis = map(int, row.split())
            carrier = Carrier(tuple(axis), keep)
            totals["old ranks", odd] += 1
            central = list(carrier.central_ranks(odd))
            if central:
                totals["central carriers", odd] += 1
                totals["central counts", odd] += len(central)
            final = [m for m in central if carrier.permits_rotations(m, odd)]
            if final:
                totals["full carriers", odd] += 1
                totals["full counts", odd] += len(final)
                print(keep, odd, *axis, *final, file=out)
    return totals


def summarize(directory, first, last):
    print(
        "retained orbits ordered-even ordered-odd central-even central-odd full-even full-odd"
    )
    for k in range(first, last + 1):
        actual = iter((directory / f"ranks-{k}").read_text().splitlines())
        rank_totals = [0, 0]
        representatives = 0
        for expected in retained_masks(k):
            representatives += 1
            for parity in (0, 1):
                mask, odd, axial, missing, incompatible, ordered = map(
                    int, next(actual).split()
                )
                assert (mask, odd) == (expected, parity)
                assert axial + missing + incompatible + ordered == 34560
                rank_totals[parity] += ordered
        assert next(actual, None) is None
        result = resolve(directory, k)
        assert rank_totals == [result["old ranks", e] for e in (0, 1)]
        full = [result["full counts", e] for e in (0, 1)]
        print(
            len(OLD) - k,
            representatives,
            *rank_totals,
            *(result["central counts", e] for e in (0, 1)),
            *full,
            flush=True,
        )
        assert full == [0, 0], "rotations alone leave cases; inspect the remaining file"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("generate", "resolve", "summarize"))
    parser.add_argument("directory", type=Path)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    args = parser.parse_args()
    if not 0 <= args.first <= args.last < len(OLD):
        parser.error("deletion range must be between zero and twenty")
    if args.action == "generate":
        generate(args.directory, args.first, args.last)
    elif args.action == "resolve":
        for k in range(args.first, args.last + 1):
            print("deleted", k, sorted(resolve(args.directory, k).items()))
    else:
        summarize(args.directory, args.first, args.last)


if __name__ == "__main__":
    main()
