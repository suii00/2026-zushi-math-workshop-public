"""Test the remaining rich costs 4 and 5 for six thin triple witnesses."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-18/geometry"))
from six_axes import THIN_AXES, indexed, trial
from audit_low_usefulness import ON, bits
from fifteen_thin_incidence15 import rich_mask_at


def rich_choices(records, hard, cost):
    """List rich demands together with the hard old pivots still needed."""
    result = defaultdict(set)

    def visit(i, left, mask, fresh, demand):
        if not left:
            missing = hard & ~mask
            if missing.bit_count() + max(0, 9 - fresh) <= 12:
                result[missing].add(demand)
            return
        if i == len(records):
            return
        ray, choices = records[i]
        for value, slots, covered, new in choices:
            if value <= left:
                extra = ((ray, slots),) if slots else ()
                visit(i+1, left-value, mask | covered, fresh+new, demand+extra)

    visit(0, cost, 0, 0, ())
    return [(missing, bits(i for i, _ in demand), demand)
            for missing, options in result.items() for demand in options]


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def run(cost, profiles):
    # A bit represents a deletion orbit. Intersect all six eligibility rows
    # before inspecting any individual rich support.
    rows = [0] * len(THIN_AXES)
    demands = []
    for j, (hard, rich, thin) in enumerate(profiles):
        demands.append(rich_choices(rich, hard, cost))
        for i, _ in thin:
            rows[trial.THIN_INDEX[i]] |= 1 << j
    print("cost", cost, "orbits", len(profiles), "rich options", sum(map(len, demands)), flush=True)
    counts = Counter(supports=0, endpoint_tests=0)
    for group in indexed(cost)[0]:
        viable = (1 << len(profiles)) - 1
        for i in indices(group):
            viable &= rows[i]
            if not viable:
                break
        if not viable:
            continue
        rays = tuple(THIN_AXES[i] for i in indices(group))
        endpoints = bits({p for i in rays for p in ON[i]})
        # Only selected rich lines can supply a charged incidence.
        sites = [(a, rich_mask_at(p)) for p, a in trial.thin_intersections(rays)
                 if a + rich_mask_at(p).bit_count() > 2]
        counts["groups"] += 1
        for j in indices(viable):
            counts["eligible"] += 1
            for missing, rich_mask, demand in demands[j]:
                if missing & ~endpoints:
                    continue
                counts["endpoint_tests"] += 1
                bonus = sum(max(0, a + (mask & rich_mask).bit_count() - 2) for a, mask in sites)
                if bonus >= cost:
                    counts["supports"] += 1
                    raise RuntimeError((cost, j, rays, demand))
    print("completed cost", cost, sorted(counts.items()), flush=True)


def main():
    trial.RICH_CAP = (*trial.RICH_CAP[:6], 5)
    profiles = defaultdict(list)
    for j, dead in enumerate(trial.deletions(), 1):
        for origin, hard, _, rich, thin, allowed in trial.arithmetic(dead, 6, 6):
            assert not origin
            for cost in allowed:
                profiles[cost].append((hard, rich, thin))
    print("orbit census", j, {c: len(p) for c, p in profiles.items()}, flush=True)
    assert j == 18102 and {c: len(p) for c, p in profiles.items()} == {4: 408, 5: 1668}
    for cost in (5, 4):
        run(cost, profiles[cost])


if __name__ == "__main__":
    main()
