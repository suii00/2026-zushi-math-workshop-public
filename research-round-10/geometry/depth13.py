"""Replay a family of fool's-solitaire positions on subdivided arms."""
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-9/geometry"))
from many_arms13 import strategy


def replay(depths, leaves, handle_length):
    m = len(depths)
    handle = [0, *range(2*m+1, 2*m+handle_length+1)]
    edges = set(zip(handle, handle[1:]))
    moves = strategy(m, handle_length)
    cursor = handle[-1]+1
    for j, (depth, count) in enumerate(zip(depths, leaves)):
        path = [0, 2*j+1, 2*j+2, *range(cursor, cursor+depth-2)]
        cursor += depth-2
        edges.update(zip(path, path[1:]))
        edges.update((path[-1], leaf) for leaf in range(cursor,cursor+count))
        moves.extend((path[t], path[t-1], path[t-2]) for t in range(4,depth+1,2))
        if depth % 2:
            moves.append((cursor, path[-1], path[-2]))
        cursor += count
    edges = {tuple(sorted(edge)) for edge in edges}
    board = set(range(1,cursor))
    for a,b,c in moves:
        assert tuple(sorted((a,b))) in edges and tuple(sorted((b,c))) in edges
        assert a in board and b in board and c not in board
        board.difference_update((a,b))
        board.add(c)
    assert all(not {u,v} <= board for u,v in edges) and 0 in board
    alpha0 = sum(leaves)+sum(d//2 for d in depths)+(handle_length+1)//2
    alpha = alpha0+max(0, int(handle_length%2==0)-sum(d%2==0 for d in depths))
    # Independent tree dynamic program checks the independence number.
    adj = [[] for _ in range(cursor)]
    for u,v in edges:
        adj[u].append(v)
        adj[v].append(u)
    def independent(v,parent):
        child = [independent(w,v) for w in adj[v] if w != parent]
        return sum(max(a,b) for a,b in child), 1+sum(a for a,b in child)
    assert max(independent(0,-1)) == alpha
    assert len(board) == alpha0-m and 2*len(board) >= alpha
    return len(board), alpha

if __name__ == "__main__":
    total = 0
    for m in (2,3,4):
        for ds in product(range(2,7), repeat=m):
            for length in range(3,11):
                replay(ds,tuple(1+(d+j)%3 for j,d in enumerate(ds)),length)
                total += 1
    print("legal moves, terminal independence, count, and tree DP verified on", total,"trees")
    print("example d=(3,5,7), p=(2,1,3), L=6: terminal pegs, alpha =",replay((3,5,7),(2,1,3),6))
