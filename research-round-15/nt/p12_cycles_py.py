"""Problem 12 (Round 12): Independent Python verification of OEIS A352641 (mod-n Van Eck)
for n = 1..30 and exact preperiod / state-period / output-period / block verification for n = 1, 3, 4."""


def check_a352641(n, max_steps=100000):
    last = [-1] * n
    x = 0
    seen = {}
    seq = []
    for k in range(1, max_steps + 1):
        if n <= 4:
            st = (k % n, x, tuple(-1 if last[v] == -1 else last[v] % n for v in range(n)))
            if st in seen:
                k0 = seen[st]
                per = k - k0
                out = seq[k0 - 1:]
                min_p = per
                for d in range(1, per + 1):
                    if per % d == 0 and all(out[i] == out[i % d] for i in range(per)):
                        min_p = d
                        break
                return ("CYCLE", k0 - 1, per, min_p, out[:min_p])
            seen[st] = k
            seq.append(x)
        nxt = 0 if last[x] == -1 else (k - last[x]) % n
        last[x] = k
        if n > 4 and x == 1 and nxt == 1:
            return ("CONST_1", k)
        if n == 2 and x == 1 and nxt == 1:
            return ("CONST_1", k)
        x = nxt
    return ("TIMEOUT", max_steps)


def main():
    r1 = check_a352641(1)
    r3 = check_a352641(3)
    r4 = check_a352641(4)
    assert r1 == ("CYCLE", 1, 1, 1, [0])
    assert r3 == ("CYCLE", 6, 21, 7, [2, 2, 1, 0, 1, 2, 1])
    assert r4 == ("CYCLE", 42, 28, 7, [3, 1, 3, 2, 2, 1, 0])
    print("Exact cycles verified:")
    print("  n=1:", r1)
    print("  n=3:", r3)
    print("  n=4:", r4)
    for n in range(2, 31):
        if n in (3, 4):
            continue
        res = check_a352641(n)
        assert res[0] == "CONST_1", (n, res)
    print("All n in [2..30] \\ {3,4} independently verified to enter constant 1.")


if __name__ == "__main__":
    main()
