"""Build the incompatibility graph of partial residuals and exact clique witnesses."""
from pathlib import Path
from collections import defaultdict
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]/'research-round-3/gale'))
from check_box17 import losing_table


def maximal_profiles(table):
    profiles = defaultdict(lambda: [0, 0])
    suffixes = {}
    for heaps, losing in table.items():
        if heaps[0] == 0:
            continue
        for width in range(heaps[-1].bit_length() + 1):
            suffix = tuple(x >> width for x in heaps)
            index = suffixes.setdefault(suffix, len(suffixes))
            prefix = (width, tuple(x % (1 << width) for x in heaps))
            profiles[prefix][int(losing)] |= 1 << index
    unique = {tuple(pair): prefix for prefix, pair in profiles.items()}
    maximal = []
    for (win, lose), prefix in sorted(unique.items(), key=lambda item: -bin(item[0][0] | item[0][1]).count('1')):
        # Any neighbor of the narrower profile is also a neighbor of its extension.
        if not any(win & w == win and lose & l == lose for w, l, _ in maximal):
            maximal.append((win, lose, prefix))
    return maximal, list(suffixes), len(profiles), len(unique)


def maximum_clique(rows):
    edges = [sum(1 << j for j, (c, d, _) in enumerate(rows) if a & d or b & c)
             for a, b, _ in rows]
    best = []
    nodes = 0
    def extend(pool, clique):
        nonlocal best, nodes
        nodes += 1
        if not pool:
            if len(clique) > len(best):
                best = clique
            return
        colors, ordered = [], []
        todo, color = pool, 0
        while todo:
            color += 1
            layer = todo
            while layer:
                bit = layer & -layer
                vertex = bit.bit_length()-1
                layer &= ~bit & ~edges[vertex]
                todo ^= bit
                colors.append(color)
                ordered.append(vertex)
        for vertex, bound in zip(reversed(ordered), reversed(colors)):
            if len(clique) + bound <= len(best):
                return
            extend(pool & edges[vertex], clique+[vertex])
            pool ^= 1 << vertex
    extend((1 << len(rows))-1, [])
    return [rows[v] for v in best], nodes


def certificate(bound):
    table = losing_table(bound)
    rows, suffixes, prefixes, unique = maximal_profiles(table)
    clique, nodes = maximum_clique(rows)
    selected = [p for w,l,p in clique]
    witnesses = []
    for i, (w,l,p) in enumerate(clique):
        for j, (x,y,q) in enumerate(clique[:i]):
            diff = (w & y) | (l & x)
            suffix = suffixes[(diff & -diff).bit_length()-1]
            pos = [tuple(lo + (h << k) for lo,h in zip(low,suffix)) for k,low in (p,q)]
            for (k,_), heaps in zip((p,q),pos):
                assert 0 < heaps[0] and list(heaps) == sorted(heaps) and heaps[-1] <= bound
                assert heaps[-1].bit_length() == k + max(suffix).bit_length()
            assert table[pos[0]] != table[pos[1]]
            witnesses.append((i,j,suffix))
    print(f'B={bound} sorted input prefixes={prefixes}; distinct profiles={unique}; maximal profiles={len(rows)}; search nodes={nodes}; clique={len(clique)}; pairs={len(witnesses)}', flush=True)
    return dict(bound=bound,prefixes=selected,witnesses=witnesses),table


if __name__ == '__main__':
    data,_ = certificate(23)
    Path(sys.argv[1]).write_text(json.dumps(data,separators=(',',':'))+'\n')
