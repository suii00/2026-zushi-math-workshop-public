"""Direct checks on small boards and on candidate I-memberships."""
from itertools import product
from check_odd_arm_sweep_small import board


def words(m):
    valid = set()
    for w in product("AB", repeat=2*m):
        if not all(w[i] != w[i+1] for i in range(0, 2*m, 2)):
            continue
        u = "".join(w)
        if "AA" in u:
            continue
        valid.add(u)
        # The isolated path in H has no extra neighbours. Test
        # independence among outside vertices with a unique A-neighbour.
        special = {i for i in range(len(u)) if u[i] == "B"
                   and sum(0 <= j < len(u) and u[j] == "A" for j in (i-1, i+1)) == 1}
        assert all(i+1 not in special for i in special) == ("BB" not in u)
    assert valid == {"AB"*i + "BA"*(m-i) for i in range(m+1)}
    return len(valid)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    print("assignments", sum(map(words, range(1, 10))))
    for k in (6, 8):
        for fork in (False, True):
            board(k, fork)
