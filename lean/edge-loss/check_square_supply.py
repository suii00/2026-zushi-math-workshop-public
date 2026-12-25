"""Replay the four component operations using fresh square branches."""

from check_square_fan import EDGES


def replay(action, first=False):
    # Capital X,Y are a two-site component on which we simulate a letter.
    # The only edge from the component to a square goes via e.
    count = {"C": 2, "L": 1, "U": 3, "D": 1}[action] - first
    vertices = ["x", "y", "a", "b", "c"]
    edges = [("X", "Y"), ("e", "X")]
    for i in range(count):
        names = [v+str(i) for v in vertices]
        edges += [(names[x], names[y]) for x,y in EDGES]
        edges.append(("e", names[0]))
    full = {v for edge in edges for v in edge}
    initial, final = {"C": ("Y", "XY"), "D": ("XY", "Y"),
                      "U": ("XY", ""), "L": ("X", "Y")}[action]
    pegs = (full - {"X", "Y", "e"}) | set(initial)
    if first:
        pegs.add("e")

    def jump(x, y, z):
        assert len({x,y,z}) == 3
        for edge in [(x,y),(y,z)]:
            assert edge in edges or edge[::-1] in edges
        assert x in pegs and y in pegs and z not in pegs
        pegs.difference_update({x,y})
        pegs.add(z)

    def donor(i, dest):
        x,y,a,b,c = [v+str(i) for v in vertices]
        jump(x, "e", dest)
        jump(a, y, x)
        jump(c, b, a)

    if not first:
        jump("y0", "x0", "e")
    if action in ("L", "C"):
        if not first:
            jump("b0", "a0", "y0")
            jump("c0", "y0", "x0")
        if action == "L":
            jump("e", "X", "Y")
        else:
            donor(count-1, "X")
    else:
        if action == "U":
            donor(1, "x0")
        else:
            jump("X", "e", "x0")
        jump("b0", "a0", "y0")
        jump("x0", "y0", "a0")
        if action == "U":
            jump("Y", "X", "e")
            donor(2, "x0")
    assert pegs & {"X", "Y", "e"} == set(final)
    squares = pegs - set(final)
    assert all(x not in squares or y not in squares for x,y in edges)
    return 2*count-len(squares)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for op, fee in zip("CDUL", [1,0,-1,1], strict=True):
        for first in range(1+(op in "CL")):
            loss = replay(op, first)
            assert loss == fee-first
            print(op, first, loss)
