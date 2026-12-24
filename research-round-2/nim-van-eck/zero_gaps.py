"""Compare first discoveries after zero with consecutive zeros at distance two."""
from array import array


def check(length=50_000_000):
    last = array("I", [0]) * length  # Stored indices start at one.
    following_zero = set()
    fresh_after_zero, gaps_two = [], []
    value, previous_value, last_zero, smallest_missing = 0, None, None, 0
    zeros = 0
    for i in range(length):
        prior = last[value]
        if previous_value == 0 and value:
            following_zero.add(value)
            if prior == 0:
                fresh_after_zero.append((i - 1, value))
        if value == 0:
            if last_zero is not None and i - last_zero == 2:
                gaps_two.append((last_zero, previous_value))
            zeros += 1
            last_zero = i
        last[value] = i + 1
        if value == smallest_missing:
            while last[smallest_missing]:
                smallest_missing += 1
        previous_value, value = value, i + 1 - prior if prior else 0
        if i + 1 in (1_000_000, 10_000_000, 20_000_000, length):
            # The final step following a fresh term can be outside the prefix.
            assert gaps_two == [w for w in fresh_after_zero if w[0] + 2 <= i]
            missing_gap = next(k for k in range(1, length) if k not in following_zero)
            print(f"N={i+1} zeros={zeros} least_missing={smallest_missing} "
                  f"distinct_positive_zero_gaps={len(following_zero)} "
                  f"least_missing_zero_gap={missing_gap} max_zero_gap={max(following_zero)}")
    print("First discoveries immediately after zero (zero index, new value):", fresh_after_zero)
    print("Distance-two pairs of zeros (first index, intervening value):", gaps_two)


if __name__ == "__main__":
    check()
