"""Count additional residuals from three-column continuations on a smaller subcube."""
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-2/games-sequences"))
from pass_states import completions, independent_masks, full_cube


def profiles(get_masks):
    # Use the exact same eight MSB-prefix columns for the large and small groups.
    masks = [get_masks(256, 1), get_masks(512, 2), get_masks(1024, 4), get_masks(1024, 8)]
    zero = (0, 0, 127)
    assert all(zero not in m for m in masks)
    prefixes = set(masks[0]).union(masks[1], masks[2], [zero])

    def old_signature(q):
        return tuple(m.get(q, 0) for m in masks[:3])

    old = {old_signature(q) for q in prefixes}
    small = {q for q in prefixes if max(q) < 128}.union(masks[3])
    refinements = defaultdict(set)
    for prefix in small:
        refinements[old_signature(prefix)].add(masks[3].get(prefix, 0))
    return old, dict(refinements)


def main():
    table = completions(1024)
    mex = profiles(lambda side, radix: full_cube([r[:side] for r in table[:side]], radix))
    independent = profiles(independent_masks)
    assert mex == independent
    old, refined = mex
    extra = sum(len(s) - 1 for s in refined.values())
    split = sum(len(s) > 1 for s in refined.values())
    print(f"old signatures={len(old)}; split old signatures={split}; extra states={extra}")
    print(f"numerical lower bound={len(old) + extra}; exact profile sets agree for both algorithms")


if __name__ == "__main__":
    main()
