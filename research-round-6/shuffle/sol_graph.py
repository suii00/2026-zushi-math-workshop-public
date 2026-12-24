"""Recover the quotient from a direct scan of the full fourth iterates."""
from hashlib import sha256
from pathlib import Path
from sys import argv


SEEDS = (
    "01232101301032313031323010310123210",
    "0123031321310120103010210131231303210",
)
CONTEXT = 160


def adjacent_pairs(word):
    return set(zip(word, word[1:]))


def quotient(seed):
    alphabet = b"0123"
    rotations = [bytes.maketrans(alphabet, alphabet[shift:] + alphabet[:shift])
                 for shift in range(4)]
    images = [seed.encode().translate(rotation) for rotation in rotations]

    def substitute(word):
        return b"".join(images[letter - ord("0")] for letter in word)

    second = substitute(images[0])
    third = substitute(second)
    fourth = substitute(third)
    # Every letter occurs in the first iterate. The next pair set therefore
    # depends only on today's pair set via the fixed choice of images.
    pairs = adjacent_pairs(second)
    if set(images[0]) != set(alphabet) or pairs != adjacent_pairs(third):
        raise ValueError("adjacent pair set has not stabilized")
    if len(seed)**2 < CONTEXT or not seed.startswith("0"):
        raise ValueError("the second-level blocks do not suffice")

    words = {fourth[i:i + CONTEXT + 1] for i in range(len(fourth) - CONTEXT)}
    canonical = {word for word in words if word[0] == ord("0")}
    if len(canonical)*4 != len(words) or any(
        word.translate(rotation) not in words
        for rotation in rotations for word in canonical
    ):
        raise ValueError("factor set is not invariant under translation")

    arcs = []
    for word in canonical:
        shift = word[1] - ord("0")
        target = word[1:].translate(rotations[(-shift) % 4])
        arcs.append((word[:-1], target, word[-1] - ord("0"), shift))
    vertices = sorted({u for u, _, _, _ in arcs} | {v for _, v, _, _ in arcs})
    ids = {word: i for i, word in enumerate(vertices)}
    rows = sorted((ids[u], ids[v], c, d) for u, v, c, d in arcs)
    header = f"{len(vertices)} {len(rows)}\n"
    graph = header + "".join(f"{u} {v} {c} {d}\n" for u, v, c, d in rows)
    return graph.encode(), len(pairs), len(words), len(vertices), len(rows)


def main(output):
    for i, seed in enumerate(SEEDS, 1):
        graph, pairs, factors, vertices, arcs = quotient(seed)
        if output is not None:
            (output / f"graph{i}").write_bytes(graph)
        print(f"graph{i} image_len={len(seed)} pairs={pairs} factors={factors} "
              f"vertices={vertices} arcs={arcs} sha256={sha256(graph).hexdigest()}")


if __name__ == "__main__":
    main(Path(argv[1]) if len(argv) > 1 else None)
