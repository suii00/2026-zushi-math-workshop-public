"""Problem 06 (Round 12):
1) Structural Parikh obstruction on Keranen's 85-letter seed for Makela's period>=2 abelian-square
   problem: out of 6^12/6 ~ 3.6e8 length-2 Parikh codings, ONLY 7 canonical assignments (mod S_3)
   survive block-aligned period>=2 checks on the 85-letter seed, and 0 of their 112 concrete
   letter-orderings survive intra-block (odd-offset) cuts on the 85-letter seed itself.
2) Clean iterative additive-cube-free words of length 600 on both of Rao's open ternary alphabets
   {0,1,2} and {0,1,3}."""
from itertools import product

SEED = (
    "abcacdcbcdcadcdbdaba"
    "cabadbabcbdbcbacbcdcacbabd"
    "abacadcbcdcac"
    "dbcbacbcdcacdcbdcdadbdcbca"
)


def verify_keranen_obstruction():
    assert len(SEED) == 85
    edges = [(SEED[i], SEED[i + 1]) for i in range(84)]
    pairs = []
    for e in edges:
        if e not in pairs:
            pairs.append(e)
    assert len(pairs) == 12
    pair_idx = [pairs.index(e) for e in edges]

    PARIKHS = [(2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    WORDS = {
        (2, 0, 0): ["aa"], (0, 2, 0): ["bb"], (0, 0, 2): ["cc"],
        (1, 1, 0): ["ab", "ba"], (1, 0, 1): ["ac", "ca"], (0, 1, 1): ["bc", "cb"],
    }
    S3 = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

    survivors = []
    assign = [None] * 12

    def suffix_ok(pos):
        r0 = r1 = r2 = 0
        l0 = l1 = l2 = 0
        for k in range(1, (pos + 1) // 2 + 1):
            pa = assign[pair_idx[pos + 1 - k]]
            r0 += pa[0]; r1 += pa[1]; r2 += pa[2]
            if k == 1:
                pl = assign[pair_idx[pos - 1]]
                l0, l1, l2 = pl
            else:
                pr = assign[pair_idx[pos + 1 - k]]
                a1 = assign[pair_idx[pos + 1 - 2 * k]]
                a2 = assign[pair_idx[pos + 2 - 2 * k]]
                l0 += a1[0] + a2[0] - pr[0]
                l1 += a1[1] + a2[1] - pr[1]
                l2 += a1[2] + a2[2] - pr[2]
            if r0 == l0 and r1 == l1 and r2 == l2:
                return False
        return True

    def bt(pos):
        if pos == 84:
            t = tuple(assign)
            best = min(tuple((p[pm[0]], p[pm[1]], p[pm[2]]) for p in t) for pm in S3)
            if best == t:
                survivors.append(t)
            return
        pi = pair_idx[pos]
        if assign[pi] is not None:
            if suffix_ok(pos):
                bt(pos + 1)
        else:
            for pk in PARIKHS:
                assign[pi] = pk
                if suffix_ok(pos):
                    bt(pos + 1)
                assign[pi] = None

    bt(0)
    assert len(survivors) == 7

    def has_ab_sq_ge2(w):
        n = len(w)
        pa = [0] * (n + 1)
        pb = [0] * (n + 1)
        for i, c in enumerate(w):
            pa[i + 1] = pa[i] + (c == "a")
            pb[i + 1] = pb[i] + (c == "b")
        for h in range(2, n // 2 + 1):
            for i in range(n - 2 * h + 1):
                if (pa[i + h] - pa[i] == pa[i + 2 * h] - pa[i + h] and
                        pb[i + h] - pb[i] == pb[i + 2 * h] - pb[i + h]):
                    return (i, h)
        return None

    total_ord = 0
    total_ok = 0
    for surv in survivors:
        for choice in product(*(WORDS[pk] for pk in surv)):
            total_ord += 1
            w = "".join(choice[pi] for pi in pair_idx)
            if has_ab_sq_ge2(w) is None:
                total_ok += 1
    assert total_ord == 112 and total_ok == 0
    print(f"Keranen 85-letter seed Parikh obstruction: {len(survivors)} canonical survivors, {total_ord} orderings tested, {total_ok} survive intra-block cuts.")


def find_additive_cube_free(alphabet, target_len=600):
    w = []
    pref = [0]
    stack = [0]
    steps = 0
    while len(w) < target_len and stack:
        idx = stack[-1]
        if idx == len(alphabet):
            stack.pop()
            if w:
                w.pop()
                pref.pop()
            continue
        stack[-1] = idx + 1
        val = alphabet[idx]
        w.append(val)
        pref.append(pref[-1] + val)
        steps += 1
        L = len(w)
        ok = True
        for h in range(1, L // 3 + 1):
            s3 = pref[L] - pref[L - h]
            s2 = pref[L - h] - pref[L - 2 * h]
            if s2 == s3 and (pref[L - 2 * h] - pref[L - 3 * h]) == s2:
                ok = False
                break
        if ok:
            stack.append(0)
        else:
            w.pop()
            pref.pop()
    assert len(w) == target_len
    # Independent full-word additive-cube verification
    for h in range(1, target_len // 3 + 1):
        for i in range(target_len - 3 * h + 1):
            a = pref[i + h] - pref[i]
            b = pref[i + 2 * h] - pref[i + h]
            c = pref[i + 3 * h] - pref[i + 2 * h]
            assert not (a == b == c), f"Additive cube at i={i}, h={h}"
    print(f"Rao alphabet {alphabet}: verified additive-cube-free word of length {target_len} (steps={steps}), prefix={''.join(map(str, w[:40]))}")


def main():
    verify_keranen_obstruction()
    find_additive_cube_free([0, 1, 2], 600)
    find_additive_cube_free([0, 1, 3], 600)


if __name__ == "__main__":
    main()
