"""Exclude every 13-vertex, 23-edge candidate by checked short-cycle certificates."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def graph6(word):
    n = 13
    assert len(word) == 14 and word[0] == n+63 and all(63 <= b <= 126 for b in word)
    bits = [(b-63) >> i & 1 for b in word[1:] for i in reversed(range(6))]
    return [(i,j) for (i,j), b in zip(((i,j) for j in range(n) for i in range(j)), bits) if b]


def adjacency(edges):
    adj = [[] for _ in range(13)]
    for e, (u,v) in enumerate(edges):
        adj[u].append((v,e))
        adj[v].append((u,e))
    return adj


def cycles(adj, limit):
    def extend(start, vertex, used, path):
        for other, edge in adj[vertex]:
            if other == start:
                if len(path) >= 2 and path[0] < edge:
                    yield path + (edge,)
            elif other > start and other not in used and len(path)+1 < limit:
                yield from extend(start, other, used | {other}, path + (edge,))
    for start in range(len(adj)):
        yield from extend(start, start, {start}, ())


def formula(adj, limit):
    # Variables only compare two edges sharing a vertex. Sign is relative to edge indices.
    comparisons = {pair for row in adj for pair in combinations(sorted(e for _,e in row),2)}
    ids = {pair: i for i,pair in enumerate(sorted(comparisons), 1)}
    def less(x,y):
        return ids[x,y] if x < y else -ids[y,x]

    clauses = []
    for row in adj:
        for x,y,z in combinations(sorted(e for _,e in row), 3):
            a,b,c = less(x,y), less(y,z), less(x,z)
            clauses.extend(((-a,-b,c), (a,b,-c)))
    for cycle in cycles(adj, limit):
        slopes = [less(x,y) for x,y in zip(cycle, cycle[1:]+cycle[:1])]
        length = len(slopes)
        if length == 4:
            for x,y in zip(slopes, slopes[1:]+slopes[:1]):
                clauses.extend(((x,y),(-x,-y)))
        else:
            # Every pattern with one nonempty run of rising slopes and one falling run
            # produces two increasing paths around this cycle in an actual total order.
            for start in range(length):
                for run in range(1,length):
                    clauses.append(tuple(-x if (i-start)%length < run else x
                                         for i,x in enumerate(slopes)))
    return len(ids), clauses


def reverse_unit_check(clauses, proof):
    """Replay textual LRAT's positive-hint fragment. Every accepted addition is entailed."""
    known = dict(enumerate(clauses, 1))
    additions = 0
    last = len(known)
    for line in proof.splitlines():
        words = line.split()
        if words[1] == "d":
            assert words[-1] == "0"
            for w in words[2:-1]:
                known.pop(int(w))
            continue
        index, *terms = map(int, words)
        assert index > last and terms[-1] == 0
        end = terms.index(0)
        claim, hints = tuple(terms[:end]), terms[end+1:-1]
        assigned = {-v for v in claim}
        proved = any(-v in assigned for v in assigned)
        for hint in hints:
            assert hint > 0
            if proved:
                continue
            reason = known[hint]
            assert not any(v in assigned for v in reason)
            free = {v for v in reason if -v not in assigned}
            assert len(free) <= 1
            if free:
                assigned.update(free)
            else:
                proved = True
        assert proved, (index, claim, hints)
        additions += 1
        if not claim:
            return additions
        known[index] = claim
        last = index
    raise ValueError("no checked empty clause")


def certify(adj, solver, directory, limit):
    variables, clauses = formula(adj, limit)
    cnf, lrat = directory/"graph.cnf", directory/"graph.lrat"
    with cnf.open("w") as f:
        print("p cnf", variables, len(clauses), file=f)
        for clause in clauses:
            print(*clause, 0, file=f)
    run = subprocess.run([solver, "-q", "--plain", "--lrat", "--no-binary", cnf, lrat],
                         capture_output=True, text=True)
    if run.returncode == 10:
        return 0
    if run.returncode != 20:
        raise RuntimeError(run.stderr)
    return reverse_unit_check(clauses, lrat.read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("geng")
    parser.add_argument("cadical")
    args = parser.parse_args()
    if not __debug__:
        parser.error("use normal Python mode so the certificate assertions run")
    generated = subprocess.run([args.geng, "-td3", "13", "23:23"], capture_output=True, check=True)
    words = generated.stdout.splitlines()
    assert len(words) == len(set(words)) == 98178
    print(generated.stderr.decode().strip(), flush=True)
    print("graph6 sha256", sha256(generated.stdout).hexdigest(), flush=True)
    counts = Counter()
    additions = 0
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for word in words:
            edges = graph6(word)
            adj = adjacency(edges)
            assert len(edges) == 23 and min(map(len, adj)) >= 3
            neighbors = [{v for v,_ in row} for row in adj]
            assert all(not (neighbors[u] & neighbors[v]) for u,v in edges)
            if any(len(a&b) >= 3 for a,b in combinations(neighbors,2)):
                counts["K2,3"] += 1
                continue
            for limit in (5,6):
                checked = certify(adj, args.cadical, directory, limit)
                if checked:
                    counts[limit] += 1
                    additions += checked
                    break
            else:
                raise ValueError(f"uncertified graph {word!r}")
    assert counts["K2,3"] == 94669 and counts[5]+counts[6] == 3509
    print("class counts", dict(counts))
    print("checked positive-hint LRAT additions", additions)


if __name__ == "__main__":
    main()
