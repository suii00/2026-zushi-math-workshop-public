"""Test proposed completion rows against the stop-at-one game on a closed box."""
from functools import lru_cache
from itertools import combinations_with_replacement


@lru_cache(maxsize=None)
def losing(heaps):
    if heaps[2] == 0:
        return True
    for i, heap in enumerate(heaps):
        for smaller in range(heap):
            child = tuple(sorted(heaps[:i] + (smaller,) + heaps[i+1:]))
            if losing(child):
                return False
    return True


ROWS = {
    (2, 5): ([6,7,5,8,9,2,0,1,3,4,12,13,10,11], [3,3,3,-3,-3,-3,1,-1]),
    (3, 4): ([2,7,0,4,3,10,9,1,13,6,5,12,11,8], [3,1,-1,-3]),
}


if __name__ == "__main__":
    limit = 96
    for heads, (prefix, cycle) in ROWS.items():
        count = 0
        for c, d in combinations_with_replacement(range(limit+1), 2):
            expected = prefix[c] if c < len(prefix) else c + cycle[(c-len(prefix)) % len(cycle)]
            result = losing(tuple(sorted((*heads, c, d))))
            assert result == (d == expected), (heads, c, d, expected, result)
            count += result
        print(f"{heads}: {count} losing pairs in the 4,753 unordered pairs through {limit}")
    print(f"{losing.cache_info().currsize:,} distinct game positions reconstructed")
