"""Compute SG values independently by enumerating each edge and both new heights."""

def direct_values(last_column):
    last_row = 24
    values = [[[0] * (last_column + 1) for _ in range(last_row + 1)] for _ in range(2)]
    for center in (0, 1):
        for left in range(last_row + 1):
            for right in range(last_column + 1):
                options = set()
                for new_center in range(center + 1):
                    # At fixed center at least one endpoint must decrease.
                    left_stop = left + int(new_center < center)
                    right_stop = right + int(new_center < center)
                    for new_left in range(left_stop):
                        options.add(values[new_center][new_left][right])
                    for new_right in range(right_stop):
                        options.add(values[new_center][left][new_right])
                grundy = 0
                while grundy in options:
                    grundy += 1
                values[center][left][right] = grundy
                if center == 0:
                    assert grundy == left ^ right
                else:
                    assert right + 1 - left <= grundy <= right + 1 + left
    return values[1]


def main():
    grundy = direct_values(590)
    for left, row in enumerate(grundy):
        for c in range(447, 495):
            assert row[c + 96] - row[c] == 96, (left, c)
    row = grundy[24]
    offset = [value-c for c, value in enumerate(row)]
    assert next(c for c in range(448)
                if all(offset[i] == offset[i+96] for i in range(c, 447))) == 410
    print('25 rows; relative SG columns 447..494 == 543..590; both next residues 15 mod 32')
    for c,step in ((409,96),(412,32),(410,48),(508,32)):
        print(f'c={c}, shift={step}, deficits={25-offset[c]}, {25-offset[c+step]}')
    assert (25-offset[508],25-offset[540]) == (2,6)
    assert offset[409] != offset[505] and offset[410] != offset[458]
    cycle = offset[447:543]
    assert [s for s in range(1,97) if cycle == cycle[s:] + cycle[:s]] == [96]


if __name__ == '__main__':
    main()
