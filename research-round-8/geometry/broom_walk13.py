"""Construct and check the handle walk for every handle length >=3."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/geometry'))
from paths13 import path_core

def strategy(length):
    assert length>=3
    return [(2,1,0),(3,0,1),(6,5,0),(1,0,3),(4,3,0)]+[(u+2,u+1,u) for u in range(6,length+3,2)]

def replay(length):
    es={frozenset(e) for e in path_core(length)}
    board=set(range(1,length+5))
    for u,v,w in strategy(length):
        assert {u,v} in es and {v,w} in es and {u,v}<=board and w not in board
        board-= {u,v}; board.add(w)
    assert 0 in board and not {2,4}&board and all(not e<=board for e in es)
    assert len(board)==(length+1)//2
    return board

if __name__=='__main__':
    for length in range(3,1001): replay(length)
    for length in range(3,12): print(length,sorted(replay(length)))
    print('all lengths 3..1000 verified; two groups of leaves remain occupied')
