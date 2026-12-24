"""Find the shortest window that recognizes the position within a substituted block."""
from collections import defaultdict
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-1' / '05-08'))
from width_graph import SEEDS


def phase_test(seed):
    width = len(seed)
    images = [bytes((a+int(d)) % 4 for d in seed) for a in range(4)]
    # Internal adjacent pairs already occur in the fixed point: all four
    # letters occur in the first block. Close under legal block joins.
    pairs = {(a,b) for w in images for a,b in zip(w,w[1:])}
    while True:
        extended = pairs | {(images[a][-1], images[b][0]) for a,b in pairs}
        if extended == pairs:
            break
        pairs = extended
    previous = None
    for size in range(1, width+1):
        phase = defaultdict(set)
        for a,b in sorted(pairs):
            word = images[a]+images[b]
            for offset in range(width):
                phase[word[offset:offset+size]].add(offset)
        ambiguous = [(f,sorted(indices)) for f,indices in sorted(phase.items())
                     if len(indices)>1]
        if not ambiguous:
            factor,indices = previous
            print(f'block={width}, pairs={len(pairs)}, minimum window={size}, '
                  f'windows={len(phase)}, previous ambiguity={factor.hex(" ")} phases={indices}')
            return
        previous = ambiguous[0]
    raise ValueError('no synchronization at this range')


if __name__ == '__main__':
    for seed in SEEDS:
        phase_test(seed)
