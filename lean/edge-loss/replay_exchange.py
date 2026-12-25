"""Check --trace output of check_exchange.cpp against the original inputs."""
from collections import Counter
from itertools import combinations
import sys


def require(ok):
    if not ok:
        raise ValueError('invalid exchange proof')


def link(u, v):
    require(u != v)
    return (min(u, v), max(u, v))


def graph(code):
    parent, depth, stack, edges, children = {}, {}, [], set(), Counter()
    for c in code:
        if c == '(':
            v = len(depth)
            depth[v] = len(stack)
            if v:
                parent[v] = stack[-1]
                children[parent[v]] += 1
                edges.add(link(v, parent[v]))
            stack.append(v)
        else:
            require(c == ')' and stack)
            stack.pop()
    require(not stack)
    return parent, depth, edges, children


def inside(n, mask):
    require(0 <= mask < 2**n)
    return {v for v in range(n) if mask & (1 << v)}


def pairs(vertices):
    return set(combinations(sorted(vertices), 2))


def weight_ok(p, s, exponent, root):
    # Doubled expression for a+b*sqrt(5) on each side.
    a, b = 2, 0
    for _ in range(exponent):
        a, b = (a + 5*b)//2, (a + b)//2
    a += (1 if root else 2) - p - 2*s
    b += int(root) - p
    if a >= 0:
        return b >= 0 or a*a >= 5*b*b
    return b >= 0 and a*a <= 5*b*b


def replay(fields, exponent, n, edges, target, prescribed=None):
    power, value, hole = map(int, fields[:3])
    require(power == exponent and 0 <= hole < n)
    sites = set(range(n))
    occupied = sites - {hole}
    outside = {n, n+1}
    graph_edges = edges | {(0, n), (n, n+1)}
    word = ''
    for move in fields[3:]:
        a, b, c = map(int, move.split(','))
        require(len({a, b, c}) == 3 and link(a, b) in graph_edges
                and link(b, c) in graph_edges)
        require(({a, b} - outside) <= occupied and c not in occupied)
        occupied -= {a, b}
        if c in sites:
            occupied.add(c)
        if {a, b, c} & outside:
            if (a, b, c) == (n+1, n, 0):
                word += 'F'
            elif (a, b, c) == (0, n, n+1):
                word += 'E'
            elif (a, b) == (n, 0) and c in sites:
                word += 'S'
            else:
                require((b, c) == (0, n) and a in sites)
                word += 'R'
    require(word[:2] in ('FS', 'SF', 'FF', 'FE'))
    require(word.count('E') + word.count('R') <= n)
    p = word.count('F') + word.count('E')
    require(weight_ok(p, len(word)-p, exponent, 0 in target))
    require(occupied == inside(n, value) and not pairs(occupied) & edges)
    # The witnesses happen to respect the post-omission root bound as well.
    require(weight_ok(p, len(word)-p, exponent, 0 in occupied))
    if prescribed is None:
        require(occupied <= target and len(target-occupied) <= 1)
    else:
        require(occupied == prescribed)
    stats['witnesses'] += 1
    stats['jumps'] += len(fields)-3
    stats['max-out'] = max(stats['max-out'], word.count('E') + word.count('R'))


def obstacles(depth_min, yset, target, parent, depth, edges, children):
    new = yset - target
    require(0 not in new and 1 <= len(new) <= 2 and len(yset) >= len(target)-1)
    require(not pairs(yset) & edges)
    blocked = pairs(yset) - pairs(target)
    for y in new:
        require(depth[y] >= depth_min)
        x = parent[y]
        if x in target or children[x] >= 2:
            continue
        require(depth[x] >= depth_min and children[x] == 1)
        q = parent[x]
        require(q != 0 and q in target)
        alternative = (target - {q}) | {x}
        require(not pairs(alternative) & edges)
        blocked |= pairs(alternative) - pairs(target)
        stats['auxiliary'] += 1
    return blocked


def verify(input_file):
    remaining = {}
    with open(input_file, encoding='ascii') as source:
        for row in source:
            tree, target_string, degree = row.split()
            require((tree, target_string) not in remaining)
            remaining[tree, target_string] = int(degree)
    cases = len(remaining)
    active = False
    for row in sys.stdin:
        fields = row.split()
        tag = fields[0]
        if tag == 'trees':
            require(not active and not remaining)
            continue
        if tag == 'case':
            require(not active)
            _, tree, original = fields
            degree = remaining.pop((tree, original))
            parent, depth, edges, children = graph(tree)
            n = len(depth)
            require(children[0] == degree and 15 <= n <= 19 and len(original) == n)
            require(set(original) <= {'0', '1'})
            target = {v for v, label in enumerate(original) if label == '1'}
            require(set(depth)-set(children) <= target and not pairs(target) & edges)
            proved = set()
            candidate = False
            relaxed = False
            active = True
            continue
        require(active)
        if tag == 'try':
            _, depth_min, y = fields
            depth_min = int(depth_min)
            require(depth_min == 5 or (depth_min == 3 and relaxed))
            yset = inside(n, int(y))
            candidate = True
            continue
        cut = fields.index('witness')
        data = fields[cut+1:]
        if tag == 'short':
            replay(data, n-11, n, edges, target)
            relaxed = True
        elif tag == 'edge':
            u, v = map(int, fields[1:cut])
            require(0 <= u < v < n and (u, v) not in edges | pairs(target))
            replay(data, n-12, n, edges | {(u, v)}, target)
            proved.add((u, v))
        else:
            require(tag == 'exchange' and candidate and yset == inside(n, int(fields[1])))
            replay(data, n-12, n, edges, target, yset)
            needed = obstacles(depth_min, yset, target, parent, depth, edges, children)
            require(needed <= proved)
            stats['chords'] += len(needed)
            stats['cases'] += 1
            stats['short' if depth_min == 3 else
                  'one' if len(yset-target) == 1 else 'two'] += 1
            active = False
    require(not remaining and not active and stats['cases'] == cases == 939)
    print(' '.join(f'{name}={val}' for name, val in sorted(stats.items())))


if __name__ == '__main__':
    stats = Counter()
    verify(sys.argv[1])
