"""Compare Conjecture 5's table (arXiv:1504.06926v2, pp. 17–18) to literal moves."""

LAST_C = 1024
MAX_B = 30
PERIOD = 96
WINDOW_START = 447

# b: (threshold, stated period, deficit at the threshold, one printed period).
# Exponents in the printed table denote repetition of entries or blocks.
PRINTED = {
    6: (14, 8, 12, [0] * 3 + [4] + [0, 2] * 2),
    10: (109, 16, 2, [4] + [0, 0, 0, 4] * 2 + [0, 12] + [0, 4] * 2 + [0]),
    12: (109, 16, 2, [2] + [0] * 5 + [6, 8, 2] + [0, 2, 4, 2, 0, 2, 4]),
    14: (30, 16, 28, [0] * 3 + [4] + [0, 2] * 6),
    18: (446, 32, 1, [0, 0, 0, 4] * 4 + [0, 2] * 8),
    20: (400, 32, 3, [0, 2, 0, 6] * 3 + [0, 2] + ([0] * 5 + [6, 0, 2]) * 2 + [0, 22]),
    22: (94, 32, 4, ([0, 0, 0, 4] + [0, 2] * 2) * 2 + [0, 2] * 8),
    24: (456, 32, 10, [0, 2] * 2 + [0, 16] + ([0, 2] * 3 + [0, 10]) * 2 + [0] * 9 + [16]),
    26: (126, 32, 1, [0, 0, 0, 4] * 2 + [0, 2] * 12),
    28: (104, 32, 3, [0, 2, 0, 6] * 5 + [0, 2] + [0] * 5 + [6, 0, 2, 0, 14]),
    30: (30, 32, 60, [0] * 3 + [4] + [0, 2] * 14),
}


def grundy_values(max_b, max_c):
    # With the centre unchanged, decrease one endpoint. With the centre
    # changed from 1 to 0, decrease at most one endpoint. Include equality
    # in that case so decreasing the centre alone is also represented.
    layers = []
    for center in (0, 1):
        current = []
        for b in range(max_b + 1):
            row = []
            for c in range(max_c + 1):
                reachable = set(row)
                reachable.update(prior[c] for prior in current)
                if center:
                    zero = layers[0]
                    reachable.update(zero[b][:c + 1])
                    reachable.update(zero[j][c] for j in range(b + 1))
                g = 0
                while g in reachable:
                    g += 1
                row.append(g)
            current.append(row)
        layers.append(current)
    return layers[1]


def main():
    values = grundy_values(MAX_B, LAST_C)
    # The proof in table-check.md uses 2*MAX_B normalized columns plus
    # the phase mod 32. These two matching windows determine the infinite tail.
    window_end = WINDOW_START + 2 * MAX_B
    assert window_end % 32 == (window_end + PERIOD) % 32
    for row in values:
        assert all(row[c + PERIOD] - row[c] == PERIOD for c in range(WINDOW_START, window_end))
    print("31 rows: normalized columns 447..506 = 543..602; next phases", window_end % 32)
    print("b tau period at_tau(source/computed) first_word_error first_shift_error "
          "word_errors_to_1024 least_period first_periodic_c")
    for b, (tau, period, at_tau, word) in PRINTED.items():
        assert len(word) == period
        delta = [1 + b + c - g for c, g in enumerate(values[b])]
        word_errors = [c for c in range(tau + 1, LAST_C + 1)
                       if delta[c] != word[(c - tau - 1) % period]]
        shift_errors = [c for c in range(LAST_C - period + 1)
                        if delta[c] != delta[c + period]]
        after_tau = [c for c in shift_errors if c > tau]
        cycle = delta[WINDOW_START:WINDOW_START + PERIOD]
        least = next(s for s in range(1, PERIOD + 1) if cycle == cycle[s:] + cycle[:s])
        last_failure = max((c for c in range(WINDOW_START) if delta[c] != delta[c + least]),
                           default=-1)
        print(b, tau, period, f"{at_tau}/{delta[tau]}",
              word_errors[0] if word_errors else "-", after_tau[0] if after_tau else "-",
              len(word_errors), least, last_failure + 1)
        if b == 24:
            print("printed_block:", *word)
            for start, end in ((456, 456), (457, 488), (489, 520), (521, 540)):
                print(f"delta[{start}..{end}]:", *delta[start:end + 1])
            c = word_errors[0]
            print(f"first_word: c={c}, source={word[(c - tau - 1) % period]}, actual={delta[c]}")
            c = after_tau[0]
            print(f"first_shift: c={c}, delta={delta[c]}, c+32={c+period}, delta={delta[c+period]}")
            print("specified_pair:", delta[508], delta[540])
        if b == 28:
            print("row28_shift_errors_after_tau:",
                  [(c, delta[c], delta[c + period]) for c in after_tau])


if __name__ == "__main__":
    main()
