"""Reproduce Appendix A of nim-pass-obstructions and compare ordered prefixes."""


def completions(side):
    columns = [0] * side
    table = []
    for a in range(side):
        row, used = [], 0
        for b in range(side):
            forbidden = used | columns[b] | (1 << (a ^ b))
            first_free = (~forbidden) & (forbidden + 1)
            c = 0 if a == b == 0 else first_free.bit_length() - 1
            row.append(c)
            used |= 1 << c
            columns[b] |= 1 << c
        table.append(row)
    return table


def masks(table, ordered):
    high_limit = len(table) // 4
    found = {}
    for a in range(high_limit):
        for b in range(a if ordered else 0, high_limit):
            for i in range(4):
                for j in range(4):
                    c, k = divmod(table[4*a+i][4*b+j], 4)
                    key = a, b, c
                    found[key] = found.get(key, 0) | (1 << (16*i+4*j+k))
    return found


if __name__ == "__main__":
    table = completions(512)
    published = masks(table, True)
    assert (len(published), len(set(published.values()))) == (34038, 14172)
    ordered = masks(table, False)
    assert all(table[i][j] != 4*255+k for i in range(4) for j in range(4) for k in range(4))
    print("restricted nonempty prefixes, masks:", len(published), len(set(published.values())))
    print("all ordered nonempty prefixes, masks:", len(ordered), len(set(ordered.values())))
    print("including the empty mask:", len(set(ordered.values()))+1)
