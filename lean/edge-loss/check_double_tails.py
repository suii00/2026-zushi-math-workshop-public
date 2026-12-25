"""Check the 13 terminal encodings and lift the two printed plays onto a triangle."""
from pathlib import Path
import re

md = Path("DoubleExponent.md").read_text()
cpp = Path("double_exponent.cpp").read_text()
codes = re.findall(r'\{"([()]+)", (\d+)\}', cpp)
rows = re.findall(r"^\| (\d+) \| ([0-9,]+) \| ([01]+) \|$", md, re.M)
assert len(codes) == len(rows) == 13

def edge(a, b):
    return frozenset([a, b])

def jump(state, edges, a, b, c):
    assert edge(a, b) in edges and edge(b, c) in edges
    assert a in state and b in state and c not in state
    assert a != b
    state.difference_update([a, b])
    state.add(c)

def verify(steps, edges, goal, hole, z, triangle):
    # -1 = x, -2 = p. Other outside moves supplied at p.
    state = set(range(16)) - {hole}
    if triangle:
        state.update({-2, -1})
        edges = edges | {edge(-2, -1), edge(-1, 0), edge(-2, 0)}
    word, count = "", 0
    for s in steps:
        if s.startswith("("):
            jump(state, edges, *map(int, s[1:-1].split(",")))
            continue
        count += 1
        if not triangle:
            word += s
            if s == "F":
                assert 0 not in state
                state.add(0)
            else:
                assert 0 in state and 1 not in state
                state.remove(0)
                state.add(1)
        elif s == "S" and count == 3:
            assert -2 not in state
            jump(state, edges, -1, 0, 1)
        else:
            if -2 not in state:
                state.add(-2)
                word += "F"
            if s == "S":
                jump(state, edges, -2, 0, 1)
            elif count == 3:
                jump(state, edges, -1, -2, 0)
            else:
                assert 0 not in state
                state.remove(-2)
                state.add(0)
                word += "S"
    if triangle and z:
        assert -2 not in state
        state.add(-2)
        word += "F"
    assert state == (goal - {15}) | ({-2} if triangle and z else set())
    assert word[:2] in ("SF", "FS", "FF")
    assert all(not e <= state for e in edges)
    budget = (233 * 3 + 144 * 2 if not triangle else 233 * 5 + 144 * 3)
    target = z if triangle else 0 in goal
    assert word.count("F")*233 + word.count("S")*144 <= budget + (233 if target else 144)
    return word

for index, ((code, mask), (num, parents, bits)) in enumerate(zip(codes, rows), 1):
    assert index == int(num)
    parent = list(map(int, parents.split(",")))
    stack, read = [], []
    for char in code:
        if char == "(":
            read.append(stack[-1] if stack else None)
            stack.append(len(read)-1)
        else:
            stack.pop()
    assert not stack and read == [None] + parent
    assert int(bits[::-1], 2) == int(mask)
    if index not in (6, 8):
        continue
    graph = {edge(i, p) for i, p in enumerate(parent, 1)}
    if index == 8:
        graph.update({edge(7, 10), edge(12, 15)})
    target = {i for i, b in enumerate(bits) if b == "1"}
    part = md.rsplit(f"- 第{index}組", 1)[1].split(r"\end{gathered}", 1)[0]
    hole = int(re.search(r"初期穴は (\d+)", part)[1])
    moves = re.findall(r"\(\d+,\d+,\d+\)|[FS]", part)
    print(index, verify(moves, graph, target, hole, False, False),
          [verify(moves, graph, target, hole, z, True) for z in range(2-(0 in target))])
print("encodings", len(codes))
