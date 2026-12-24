"""Check the recurring windows and apply the exact recurrence to sample family members."""
from reverse_mex import failures, grundy_cycle, mex

BASE, SUFFIX = [0, 1, 0, 1, 2], [0, 1, 2, 0, 1, 2]


def cyclic_windows(word, width):
    return {tuple((word * 2)[i:i + width]) for i in range(len(word))}


def main():
    template = BASE * 2 + SUFFIX
    windows = cyclic_windows(template, 6)
    for window in windows:
        left, current, right, _, _, fourth = window
        assert current == mex((left, right, fourth))
    for k in range(2, 201):
        c = 5*k
        prefix, word = grundy_cycle((1, 4, c))
        assert prefix == BASE * k + [3, 2, 3, 0, 1, 3]
        assert word == BASE * (k - 1) + SUFFIX
        assert cyclic_windows(word, 6) <= windows
        bad, tail, early = failures((1, 4, c), prefix, word)
        assert not bad and not tail
        assert [w for w, _, _ in early] == [c, c+1, c+2, c+5]
    print(f'{len(template)} sites, {len(windows)} distinct 6-letter windows verified')
    print('199 anchored rule sets checked; all sampled c=5k have failures at c,c+1,c+2,c+5')


if __name__ == '__main__':
    main()
