"""Check 3-window oscillation by separate depth and breadth searches."""
from collections import Counter


def dfs(word, counts, lo, hi, layers, longest):
    n = len(word)
    layers[n] += 1
    if n > len(longest[0]):
        longest[:] = [word]
    elif n and n == len(longest[0]):
        longest.append(word)
    for c in '012':
        u = word + c
        lower, upper = lo, hi
        if n >= 2:
            f = u[-3:].count('2')
            lower, upper = min(lo, f), max(hi, f)
            if upper - lower >= 2:
                continue
        a, b = counts[-1]
        counts.append((a+(c == '0'), b+(c == '1')))
        if all(any(counts[-1][i]+counts[-1-2*j][i] != 2*counts[-1-j][i]
                   for i in (0, 1)) for j in range(2, len(u)//2+1)):
            dfs(u, counts, lower, upper, layers, longest)
        counts.pop()


def bfs(low):
    # In this search each individual triple must have count in {low,low+1}.
    layer = {''}
    while layer:
        yield layer
        next_layer = set()
        for w in layer:
            for letter in '012':
                u = w + letter
                if len(u) >= 3 and u[-3:].count('2') not in (low, low+1):
                    continue
                if all(sorted(u[-2*j:-j]) != sorted(u[-j:]) for j in range(2,len(u)//2+1)):
                    next_layer.add(u)
        layer = next_layer


if __name__ == '__main__':
    counts = Counter()
    extremal = ['']
    dfs('', [(0,0)], 4, -1, counts, extremal)
    layers = [list(bfs(i)) for i in range(3)]
    for i, group in enumerate(layers):
        print('interval', i, i+1, 'maximum length', len(group)-1,
              'extremal count', len(group[-1]))
    maximum = max(map(len, layers))-1
    assert max(counts) == maximum
    for n in range(maximum+2):
        words = set().union(*(group[n] for group in layers if n < len(group)))
        print(n, len(words))
        assert counts[n] == len(words)
        if n == maximum:
            assert set(extremal) == words
    print('longest words')
    print(*sorted(extremal), sep='\n')
