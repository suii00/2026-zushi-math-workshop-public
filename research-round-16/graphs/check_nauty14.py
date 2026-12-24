"""Cross-check the three nine-vertex representatives on an unrestricted geng -t run."""
import argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import subprocess

from verify_bad14 import GRAPHS


def decode(word):
    if len(word) != 7 or word[0] != ord("H") or any(not 63 <= c <= 126 for c in word):
        raise ValueError("expected one headerless graph6 record on nine vertices")
    bits = [(value - 63) >> i & 1 for value in word[1:] for i in range(5, -1, -1)]
    pairs = [(a, b) for b in range(9) for a in range(b)]
    edges = [edge for edge, bit in zip(pairs, bits) if bit]
    assert len(edges) == 14
    return edges


def neighbors(edges):
    sets = [set() for _ in range(9)]
    for a,b in edges:
        sets[a].add(b)
        sets[b].add(a)
    return sets


def isomorphism(edges, other):
    a, b = neighbors(edges), neighbors(other)
    pattern = lambda adj, v: tuple(sorted(len(adj[w]) for w in adj[v]))
    choices = [[w for w in range(9) if pattern(a,i) == pattern(b,w)] for i in range(9)]
    order = sorted(range(9), key=lambda i: len(choices[i]))

    def place(mapping):
        if len(mapping) == 9:
            return tuple(mapping[i] for i in range(9))
        i = order[len(mapping)]
        for w in choices[i]:
            if w in mapping.values() or any((j in a[i]) != (z in b[w]) for j,z in mapping.items()):
                continue
            answer = place({**mapping, i:w})
            if answer is not None:
                return answer
        return None

    return place({})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("geng", type=Path)
    args = parser.parse_args()
    generated = subprocess.run([str(args.geng.resolve()), "-t", "9", "14:14"], capture_output=True, check=True)
    words = generated.stdout.splitlines()
    print("geng -t 9 14:14")
    print(generated.stderr.decode().strip())
    print("graph6 output SHA-256", sha256(generated.stdout).hexdigest())
    assert len(words) == len(set(words)) == 118
    seen, excluded = set(), 0
    for word in words:
        graph = decode(word)
        adj = neighbors(graph)
        assert all(not (adj[a] & adj[b]) for a,b in graph)
        if any(len(adj[a] & adj[b]) >= 3 for a,b in combinations(range(9),2)):
            excluded += 1
            continue
        matches = [(i, p) for i,g in enumerate(GRAPHS) if (p := isomorphism(g,graph)) is not None]
        assert len(matches) == 1
        i,p = matches[0]
        assert i not in seen
        seen.add(i)
        assert {tuple(sorted((p[a],p[b]))) for a,b in GRAPHS[i]} == set(graph)
        print(f"{word.decode()}: graph {i}, old->geng vertex bijection {p}")
    print(f"{len(words)} triangle-free classes; {excluded} contain K2,3; {len(seen)} remaining classes")
    assert excluded == 115 and seen == set(range(3))


if __name__ == "__main__":
    main()
