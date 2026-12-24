"""Reconstruct the quotient graphs and independently decode the width-33 files."""

import argparse
import gzip
import hashlib
from pathlib import Path


SEEDS = (
    '01232101301032313031323010310123210',
    '0123031321310120103010210131231303210',
)


def factor_graph(number):
    seed = SEEDS[number - 1]
    letters = bytes(range(4))
    substitutions = tuple(bytes((int(x) + a) % 4 for x in seed) for a in letters)
    assert substitutions[0][0] == 0 and all(set(s) == set(letters) for s in substitutions)

    def expand(word):
        return b''.join(substitutions[x] for x in word)

    twice = expand(substitutions[0])
    thrice = expand(twice)
    pairs = set(zip(twice, twice[1:]))
    assert pairs == set(zip(thrice, thrice[1:])) and len(twice) >= 161
    # Expanding an adjacent pair twice realizes its entire two-block word.
    # Every adjacent pair already occurs in twice, so the fourth iterate
    # contains every factor that spans at most two second-level images.
    fourth = expand(thrice)
    factors = {fourth[i:i + 161] for i in range(len(fourth) - 160)}

    def normalize(word):
        initial = word[0]
        return bytes((x - initial) % 4 for x in word)

    arcs = {(normalize(word[:-1]), normalize(word[1:]),
             (word[-1] - word[0]) % 4, (word[1] - word[0]) % 4)
            for word in factors}
    vertices = {word[:-1] for word in factors} | {word[1:] for word in factors}
    canonical = sorted({vertex for u, v, _, _ in arcs for vertex in (u, v)})
    index = {vertex: i for i, vertex in enumerate(canonical)}
    edges = sorted((index[u], index[v], letter, offset) for u, v, letter, offset in arcs)
    graph = (f'{len(canonical)} {len(edges)}\n' +
             ''.join(f'{u} {v} {l} {d}\n' for u, v, l, d in edges)).encode()
    outdegree = [0] * len(canonical)
    for u, _, _, _ in edges:
        outdegree[u] += 1
    assert all(outdegree)
    print(f'φ{number} length={len(seed)} pairs={len(pairs)} raw vertices={len(vertices)} '
          f'raw edges={len(factors)} quotient=({len(canonical)},{len(edges)}) '
          f'graph sha256={hashlib.sha256(graph).hexdigest()}')
    return graph, [v for v, degree in enumerate(outdegree) if degree > 1]


def read_delta(blob, offset):
    value = 0
    for shift in range(0, 67, 7):
        if offset == len(blob):
            raise ValueError('truncated code')
        part = blob[offset]
        offset += 1
        value |= (part & 127) << shift
        if part < 128:
            if part == 0:
                raise ValueError('zero delta or noncanonical varint')
            return value, offset
    raise ValueError('oversized delta')


def check_delta(path, vertices, cuts, output):
    raw = gzip.decompress(path.read_bytes())
    offset = raw.index(b'\n') + 1
    assert raw[:offset] == f'fifo-cuts-v1 33 {vertices}\n'.encode()
    digest = hashlib.sha256()

    def emit(chunk):
        digest.update(chunk)
        if output is not None:
            output.write(chunk)

    emit(raw[:offset])
    lengths = [0] * 34
    for expected in cuts:
        end = raw.index(b'\n', offset) + 1
        header = raw[offset:end]
        vertex, count = map(int, header.split())
        assert vertex == expected and count >= 0 and header == f'{vertex} {count}\n'.encode()
        emit(header)
        code = 0
        offset = end
        batch = bytearray()
        for _ in range(count):
            delta, offset = read_delta(raw, offset)
            code += delta
            top = code.bit_length() - 1
            assert top % 2 == 0 and 2 <= top <= 66
            lengths[top // 2] += 1
            batch.extend(f'{code:x}\n'.encode())
            if len(batch) >= 65536:
                emit(batch)
                batch.clear()
        emit(batch)
    assert offset == len(raw)
    print(f'{path.name} words={sum(lengths)} length32={lengths[32]} '
          f'length33={lengths[33]} decoded sha256={digest.hexdigest()}')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('number', type=int, choices=(1, 2))
    parser.add_argument('graph', type=Path)
    parser.add_argument('--delta', type=Path)
    parser.add_argument('--decoded', type=Path)
    args = parser.parse_args()
    graph, cuts = factor_graph(args.number)
    args.graph.write_bytes(graph)
    if args.delta:
        vertices = int(graph.split(maxsplit=1)[0])
        if args.decoded:
            with args.decoded.open('wb') as output:
                check_delta(args.delta, vertices, cuts, output)
        else:
            check_delta(args.delta, vertices, cuts, None)


if __name__ == '__main__':
    main()
