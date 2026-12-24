"""Problem 11 (Round 12): Independent Python verification of exhaustive modular Stanley sets
for N = 3..15 (cross-checking p11_modular_n36.cpp, which exhaustively covers all N <= 36)."""


def is_modular_py(N, A):
    seq = list(A)
    s = set(seq)
    for x in range(A[-1] + 1, 4 * N):
        ok = True
        for y in seq:
            if 2 * y - x in s:
                ok = False
                break
        if ok:
            seq.append(x)
            s.add(x)
    expected = sorted([a + N * b for b in (0, 1, 3) for a in A])
    return seq == expected


def main():
    expected_counts = {3: 2, 4: 0, 5: 0, 6: 0, 7: 0, 8: 0, 9: 7, 10: 1, 11: 0, 12: 0, 13: 0, 14: 0, 15: 0}
    for N in range(3, 16):
        mods = []

        def bt(x, cur, cur_set):
            if x == N:
                if is_modular_py(N, cur):
                    mods.append(tuple(cur))
                return
            if all(2 * y - x not in cur_set for y in cur):
                cur.append(x)
                cur_set.add(x)
                bt(x + 1, cur, cur_set)
                cur.pop()
                cur_set.remove(x)
            bt(x + 1, cur, cur_set)

        bt(1, [0], {0})
        assert len(mods) == expected_counts[N], (N, len(mods))
        for A in mods:
            m = len(A)
            assert m in (2, 4)
            s_m = 3 if m == 2 else 9
            assert N >= s_m
        print(f"Python independent N={N:2d}: #modular={len(mods)}")
    print("Independent Python verification for N=3..15 matches p11_modular_n36.cpp 100%.")


if __name__ == "__main__":
    main()
