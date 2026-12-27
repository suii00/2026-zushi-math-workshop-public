"""Check the two four-vertex stars and all nonempty matching patterns."""
from check_four_ending_small import board

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    chain = [(12, 13), (13, 14), (14, 15)]
    for x in (15, 14):
        edges = chain+[(0, 12), (4, x), (8, 15)]
        for internal in ([chain[0]], [chain[1]], [chain[2]], [chain[0], chain[2]]):
            leaves = [p for p in range(12, 16) if all(p not in e for e in internal)]
            print(x, internal, board(edges, leaves, internal), flush=True)
