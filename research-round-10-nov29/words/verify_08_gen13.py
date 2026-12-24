"""Problem 08: Independently verify the two 4-step Dekking lifting witnesses (gen 9 -> 13)
from radius_analysis.log by reconstructing the 7,685,443-char word w13 and directly counting
0s and 1s in each of the 3 blocks and checking all 4 endpoint displacements <= min_radius."""


def expand(w):
    table = {"0": "0012", "1": "112", "2": "022"}
    return "".join(table[c] for c in w)


def verify_chain(d, e, min_r, pairs):
    # Reconstruct layers 9..13
    w = "0"
    for _ in range(9):
        w = expand(w)
    layers = [w]
    for _ in range(4):
        w = expand(w)
        layers.append(w)

    print(f"Dir ({d},{e}), min_r={min_r}, gen13 len={len(layers[4])}")
    for g, (s, h) in enumerate(pairs):
        wg = layers[g]
        assert 0 <= s and s + 3 * h <= len(wg)
        blocks = [wg[s + j * h : s + (j + 1) * h] for j in range(3)]
        vals = [b.count("0") * d + b.count("1") * e for b in blocks]
        assert vals[0] == vals[1] == vals[2], f"Abelian cube failed at gen {9+g}: {vals}"
        if g > 0:
            prev_w = layers[g - 1]
            ps, ph = pairs[g - 1]
            # Image positions in expanded word:
            pref_len = [0]
            # Fast count of '0' before ps + j*ph:
            # Since len(expand(u)) = 3*len(u) + count('0' in u)
            deltas = []
            for j in range(4):
                pref = prev_w[: ps + j * ph]
                z = 3 * len(pref) + pref.count("0")
                deltas.append(abs((s + j * h) - z))
            assert max(deltas) <= min_r, f"Radius exceeded at step {g}: {deltas} > {min_r}"
            print(f"  gen {9+g}: s={s}, h={h}, value={vals[0]}, endpoint_displacements={deltas} (max={max(deltas)} <= {min_r})")
        else:
            assert 4096 <= h <= 4108
            print(f"  gen 9: s={s}, h={h}, value={vals[0]}")


def main():
    # From radius_analysis.log:
    verify_chain(8, 3, 231, [
        (31250, 4098),
        (103679, 13625),
        (344428, 45335),
        (1144934, 150743),
        (3806457, 501268),
    ])
    verify_chain(1, -7, 469, [
        (18228, 4097),
        (60919, 13346),
        (202917, 44082),
        (674752, 146356),
        (2243336, 486444),
    ])
    print("ALL 4-STEP GEN-13 WITNESSES INDEPENDENTLY VERIFIED!")


if __name__ == "__main__":
    main()
