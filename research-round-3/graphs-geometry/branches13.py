"""Check the three-jump gadget and extract witnesses on a base diameter-seven tree."""
from collections import deque


def actions(edges):
    neighbors = {}
    for a,b in edges:
        neighbors.setdefault(a, []).append(b)
        neighbors.setdefault(b, []).append(a)
    return [(a,b,c) for b,ns in neighbors.items() for a in ns for c in ns if a != c]


def jump(state, move):
    a,b,c = move
    if a in state and b in state and c not in state:
        return (state-{a,b})|{c}
    return None


def local(p,q):
    assert p>=2 and q>=1
    # Root is 0, centers 1 and 2, and leaves are numbered from 3 onwards.
    group = list(range(3,3+p)), list(range(3+p,3+p+q))
    edges = [(0,1),(0,2)] + [(i+1,a) for i,leaves in enumerate(group) for a in leaves]
    moves = set(actions(edges))
    state = set(range(1,3+p+q))
    witness = [(3,1,0),(2,0,1),(4,1,3)]
    for step in witness:
        assert step in moves
        state = jump(state, step)
        assert state is not None
    assert {0,1,2}.isdisjoint(state) and len(state)==p+q-1
    assert all(not {a,b} <= state for a,b in edges)
    return edges,witness,state


def path_witness():
    edges = [(i,i+1) for i in range(7)]
    moves = actions(edges)
    pending = deque((frozenset(set(range(8))-{h}),0,[]) for h in range(8))
    seen = set()
    while pending:
        state, crossings, seq = pending.popleft()
        if (state,crossings) in seen:
            continue
        seen.add((state,crossings))
        if crossings==1 and len(state)>=4 and all(not {a,b}<=state for a,b in edges):
            return state,seq
        for step in moves:
            updated = jump(state,step)
            crossed = 1 if {3,4} <= set(step) else 0
            if updated is not None and crossings+crossed<=1:
                pending.append((updated,crossings+crossed,seq+[step]))
    raise ValueError("no witness")


if __name__ == "__main__":
    for p in range(2,17):
        for q in range(1,17):
            local(p,q)
    state, seq = path_witness()
    print("P8 terminal pegs", sorted(state), "moves", seq)
    print("240 ordered pairs of stars checked, p=2..16, q=1..16")
