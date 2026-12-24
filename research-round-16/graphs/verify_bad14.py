"""Generate ordinary Lean proofs of badness using comparisons of arbitrary edge labels."""
import argparse
from collections import Counter, deque
from itertools import permutations
import os
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
# Edge indices are their positions in the three lists printed by the round-15 enumeration.
GRAPHS = [
    [(0,1),(0,2),(0,3),(0,4),(5,6),(7,8),(1,5),(2,5),(3,6),(4,6),(1,7),(3,7),(2,8),(4,8)],
    [(0,1),(0,2),(0,3),(0,4),(5,6),(5,7),(6,8),(1,5),(2,6),(3,6),(2,7),(4,7),(1,8),(4,8)],
    [(0,1),(0,2),(0,3),(0,4),(5,6),(5,7),(5,8),(1,5),(2,6),(3,6),(2,7),(4,7),(3,8),(4,8)],
]


def path_pairs(graph):
    index = {tuple(sorted(edge)): i for i, edge in enumerate(graph)}

    def edges(vertices):
        return tuple(index[tuple(sorted(edge))] for edge in zip(vertices, vertices[1:]))

    pairs = []
    for length in (4, 5):
        for cycle in permutations(range(9), length):
            if cycle[0] != min(cycle) or cycle[1] > cycle[-1]:
                continue
            if any(tuple(sorted(edge)) not in index for edge in zip(cycle, cycle[1:] + cycle[:1])):
                continue
            for start in range(length):
                ordered = cycle[start:] + cycle[:start]
                for end in range(1, length):
                    first = ordered[:end + 1]
                    second = (ordered[0],) + tuple(reversed(ordered[end:]))
                    pairs.append((first, second, edges(first), edges(second)))
    return pairs


def search(pairs):
    needs = [[(a, b) for path in (first, second) for a, b in zip(path, path[1:])]
             for _, _, first, second in pairs]

    def branch(reach):
        strength = Counter()
        for i, required in enumerate(needs):
            if any(reach[b] >> a & 1 for a, b in required):
                continue
            unknown = [(a, b) for a, b in required if not reach[a] >> b & 1]
            if not unknown:
                return i
            for comparison in unknown:
                strength[comparison] += 10 ** (4 - len(unknown))
        if not strength:
            raise ValueError("a comparison branch lacks a witness")

        def priority(pair):
            a, b = pair
            left, right = strength[a,b], strength[b,a]
            return 100 * min(left,right) + 7 * max(left,right), min(left,right), -a, -b

        a, b = max(strength, key=priority)
        def extend(x, y):
            upper = reach[y] | (1 << y)
            return tuple(row | upper if i == x or row >> x & 1 else row for i, row in enumerate(reach))
        return a, b, branch(extend(a,b)), branch(extend(b,a))

    return branch((0,) * 14)


def transitive_proof(source, target, facts):
    queue = deque([(source, [])])
    seen = {source}
    while queue:
        current, path = queue.popleft()
        for (a,b), term in facts.items():
            if a == current and b not in seen:
                chain = path + [term]
                if b == target:
                    result = chain[0]
                    for label in chain[1:]:
                        result = f"(le_trans {result} {label})"
                    return result
                seen.add(b)
                queue.append((b, chain))
    raise ValueError(f"unsupported comparison {source} <= {target}")


def proof_module(graph_id, graph):
    pairs = path_pairs(graph)
    tree = search(pairs)
    used = set()
    nodes = 0
    depth = 0
    def render(node, facts, level):
        nonlocal nodes, depth
        nodes += 1
        depth = max(depth, level)
        if isinstance(node, int):
            used.add(node)
            requirements = [(a,b) for path in pairs[node][2:] for a,b in zip(path, path[1:])]
            return f"(witness{node} w " + " ".join(transitive_proof(a,b,facts) for a,b in requirements) + ")"
        a,b,left,right = node
        label = f"_h{level}"
        first = render(left, {**facts, (a,b):label}, level+1)
        second = render(right, {**facts, (b,a):label}, level+1)
        return f"(Or.elim (le_total (w {a}) (w {b}))\n (fun {label} => {first})\n (fun {label} => {second}))"

    tree_proof = render(tree, {}, 0)
    body = ["import GoodPaths14\nnamespace NineVertices.Graph" + str(graph_id) + "\n",
            "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n",
            f"def graph : Graph := {graph}\n",
            "variable {α : Type*} [LinearOrder α]\n"]
    for i in sorted(used):
        a,b,p,q = pairs[i]
        get_steps = lambda vertices, edges: f"⟨{vertices[0]}, {list(zip(edges, vertices[1:]))}⟩"
        paths = [get_steps(a,p), get_steps(b,q)]
        args = []
        witnesses = []
        for seq in (p,q):
            chain = []
            for x,y in zip(seq,seq[1:]):
                label = f"h{len(args)}"
                args.append(f"({label} : w {x} ≤ w {y})")
                chain.append(label)
            conjunction = "True.intro"
            for label in reversed(chain):
                conjunction = f"⟨{label},{conjunction}⟩"
            witnesses.append(conjunction)
        body.append(f"private theorem witness{i} (w : Nat → α) {' '.join(args)} : obstruction graph w :=\n"
                    f"  ⟨{paths[0]}, {paths[1]}, by decide +kernel, {witnesses[0]}, {witnesses[1]}⟩\n")
    body.extend([f"theorem two_paths (w : Nat → α) : obstruction graph w := {tree_proof}\n",
                 "theorem no_good_labeling (w : Nat → α) : ¬ Good graph w := not_good (two_paths w)\n",
                 "#print axioms no_good_labeling\nend NineVertices.Graph" + str(graph_id) + "\n"])
    print(f"graph {graph_id}: {nodes} tree nodes, depth {depth}, {len(used)} distinct terminal witnesses", flush=True)
    return "".join(body)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    args = p.parse_args()
    dest = args.directory.resolve()
    root = HERE.parents[1]
    if dest == root or root in dest.parents:
        p.error("use a build directory outside the checkout")
    dest.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest)] + [
        str(Path(x).resolve()) for x in os.environ.get("LEAN_PATH","").split(os.pathsep) if x]))
    print(subprocess.check_output(["lean","--version"], text=True).strip(), flush=True)
    modules = [("GoodPaths14", (HERE/"GoodPaths14.lean").read_text())]
    modules.extend((f"Bad9Graph{i}", proof_module(i,g)) for i,g in enumerate(GRAPHS))
    for name, source in modules:
        (dest / (name+".lean")).write_text(source)
        proc = subprocess.run(["lean","-j1","-o",name+".olean",name+".lean"], cwd=dest,
                              text=True, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(name, proc.stdout.strip(), flush=True)
        if proc.returncode or "declaration uses 'sorry'" in proc.stdout:
            raise RuntimeError(f"{name} failed")
        if name.startswith("Bad9Graph") and "[propext, Classical.choice, Quot.sound]" not in proc.stdout:
            raise RuntimeError(f"{name} has unexpected proof dependencies")


if __name__ == "__main__":
    main()
