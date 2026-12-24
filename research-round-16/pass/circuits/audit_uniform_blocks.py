"""Minimum uniform binary widths for equal-residue modular block packing."""

from math import gcd


def required_digit(radix, period, slope, complemented):
    inverse = pow(radix, -1, period)
    step = slope
    largest = count = 0
    while True:
        magnitude = min(step, period - step) if complemented else step
        largest = max(largest, magnitude)
        count += 1
        step = step * inverse % period
        if step == slope:
            return largest, count


def minimum_width(period, modulus, complemented):
    assert period % 2 == 1 and period % modulus == 0
    slopes = [period // modulus * unit for unit in range(1, modulus) if gcd(unit, modulus) == 1]
    for width in range(1, period.bit_length() + 1):
        radix = 1 << width
        largest, slope, cycle = min((digit, slope, cycle) for slope in slopes
                                    for digit, cycle in [required_digit(radix, period, slope, complemented)])
        if largest < radix:
            return width, slope, largest, cycle
    raise AssertionError("one unsigned residue never needs more than period.bit_length() bits")


def main():
    fields = "(width, slope, largest digit magnitude, inverse-radix orbit size)"
    print("target modulus, high word period, unsigned and signed witnesses", fields)
    for m in (3, 5, 9, 15, 25, 45, 75, 225):
        print(m, m, minimum_width(m, m, False), minimum_width(m, m, True))
    print("fixed row, target modulus, high word period, unsigned and signed witnesses", fields)
    for row, modulus, odd in ((10, 5, 5), (27, 3, 15), (27, 15, 15), (35, 9, 45),
                              (35, 45, 45), (37, 25, 225), (37, 75, 225), (37, 225, 225)):
        print(row, modulus, odd, minimum_width(odd, modulus, False), minimum_width(odd, modulus, True))


if __name__ == "__main__":
    main()
