"""Check the small path and cycle tables by moves on an explicitly enlarged board."""
from itertools import product
import check_branches as b


def physical(k, root, attachment, gate):
    n = 2*k + (root is None)
    edges = [(j, j+1) for j in range(n-1)]
    if root is not None:
        edges.append((n-1, 0))
    sockets = {}
    for j, mark in enumerate(attachment):
        if mark:
            hook = 1+2*j
            w = n+2*len(sockets)
            sockets[hook] = w
            edges.extend([(hook, w), (w, w+1)])
    m = n+2*len(sockets)
    adj = [set() for _ in range(m)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)

    rules = []
    for middle in range(m):
        for x, z in product(adj[middle], repeat=2):
            if x == z:
                continue
            special = int(gate and {2, 3} <= {x, middle, z})
            if special and middle != 3:
                continue
            rules.append(((1 << x) | (1 << middle), 1 << z, "", special))
    if root is not None:
        rules.extend([(1 << root, 0, "D", 0), (0, 1 << root, "C", 0)])
        for x in adj[root]:
            rules.extend([((1 << root) | (1 << x), 0, "U", 0), (1 << root, 1 << x, "L", 0)])

    # W and the one vertex beyond it encode 11 (new), 10 (D), 00 (U), 01 (UC).
    follows = {(3, 2), (3, 0), (0, 1)}
    indexed = []
    for take, fill, op, d in rules:
        ports = [w for w in sockets.values() if (take | fill) >> w & 3]
        indexed.append((take, fill, op, d, ports))
    top = ("",) if root is None else (("D", "U") if root == 0 else ("D", "U", "UC", "UL", "UCL", "DL"))
    full = (1 << m)-1
    first = full-(root is None), "", 0
    seen, todo, out = {first}, [first], {}
    odd = sum(1 << j for j in range(1, n, 2))
    while todo:
        state, word, used = todo.pop()
        core = state & ((1 << n)-1)
        goal = word in top and not core & odd
        if root is None:
            goal = goal and core & 1 and not core >> (n-1)
        if gate and not used:
            goal = goal and not core & 4
        if goal and all((state >> w & 3) != 3 for w in sockets.values()):
            sent = sum(1 << j for j, w in sockets.items() if (state >> w & 3) < 2)
            active = sum(1 << j for j, w in sockets.items() if (state >> w & 3) == 0)
            key = word, sent, active
            out[key] = max(out.get(key, -100), 5*core.bit_count()-3*k)
        for take, fill, op, d, ports in indexed:
            if state & take != take or state & fill or used+d > 1:
                continue
            if op and not any(w.startswith(word+op) for w in top):
                continue
            nxt = state-take+fill
            if ports and any((state >> w & 3, nxt >> w & 3) not in follows for w in ports):
                continue
            key = nxt, word+op, used+d
            if key not in seen:
                seen.add(key)
                todo.append(key)
    return out


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    sizes = [(k, None, False) for k in (1, 2, 3)]
    sizes += list(product((2, 3, 4), (0, 1), (False, True)))
    runs = values = 0
    for k, root, gate in sizes:
        for marks in product((0, 1), repeat=k):
            active = sum(t << (2*j+1) for j, t in enumerate(marks))
            direct = physical(k, root, marks, gate)
            assert direct == b.schedules(k, root, active, gate), (k, root, marks, gate)
            runs += 1
            values += len(direct)
    print("physical tables", runs, values)
