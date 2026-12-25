"""Replay local path replacements in ReverseCut.md.

At the inner boundary F consumes the first two points, S just the first.
The two negative node labels stand for that boundary.  All nonnegative
vertices, including the side branches, are tracked at every step.
"""

from itertools import product, pairwise

from short_price import ONE, PHI, add, sub


def mul_phi(p):
    a,b = p
    return b,a+b


def power(j):
    assert j >= 0
    p = ONE
    for _ in range(j):
        p = mul_phi(p)
    return p


def inner(w):
    return [('F',-1) if c == 'F' else ('S',-1,-2) for c in w]


def lift(program, top, z):
    full = True
    out = []
    for cmd in program:
        if cmd[0] == 'jump':
            out.append(cmd)
            continue
        if not full:
            out.append(('F',top))
        if cmd[0] == 'F':
            out.append(('S',top,cmd[1]))
        else:
            assert cmd[0] == 'S'
            out.append(('jump',top,cmd[1],cmd[2]))
        full = False
    assert not full
    if z[top]:
        out.append(('F',top))
    return out


def replace(program, letter, action):
    count = 0
    for i, cmd in enumerate(program):
        if cmd[0] == 'jump':
            continue
        count += 1
        if count > 2 and cmd[0] == letter:
            program[i:i+1] = action(cmd)
            return
    raise AssertionError('no replacement available')


def replay(w, program, top, paths, z, discount):
    graph = set()
    for path in paths:
        for x,y in pairwise(path):
            graph.update(((x,y),(y,x)))
    bits = [1]*len(z)
    actual = ''
    outer = ''
    for cmd in program:
        if cmd[0] == 'F':
            assert cmd[1] == top and not bits[top]
            bits[top] = 1
            outer += 'F'
            continue
        if cmd[0] == 'S':
            assert cmd[1] == top and bits[top]
            bits[top] = 0
            outer += 'S'
            c = cmd[2]
            assert c >= 0 and (top,c) in graph and not bits[c]
            bits[c] = 1
            continue
        _, a,b,c = cmd
        assert len({a,b,c}) == 3 and (a,b) in graph and (b,c) in graph
        assert bits[a]
        bits[a] = 0
        if b < 0:
            assert (b,c) == (-1,-2)
            actual += 'S'
            continue
        assert bits[b]
        bits[b] = 0
        if c < 0:
            assert c == -1
            actual += 'F'
        else:
            assert not bits[c]
            bits[c] = 1
    assert actual == w and outer[:2] in ('FS','SF','FF') and tuple(bits) == z
    val = w.count('S'), w.count('F')
    for i in range(top+1):
        val = mul_phi(val)
        if not z[i]:
            val = sub(val, PHI)
    assert sub(val,discount) == (outer.count('S'),outer.count('F'))


def direct(w, z):
    # Three side vertices, two replaced together, one at the same level.
    x,y,v = 5,6,7
    z += (0,0,0)
    p = inner(w)
    for top in range(5):
        p = lift(p, top, z)
        if top == 2:
            replace(p, 'S', lambda cmd: [('jump',v,2,cmd[2])])
            replace(p, 'F', lambda cmd: [('jump',y,x,2)])
    replay(w, p, 4, [range(-2,5), (2,x,y), (2,v)], z, add(power(3),power(2)))


def restore(w, z):
    # z is the target, v is the vertex called z in the manuscript.
    x,y,v = 6,7,8
    z += (1,0,1)
    p = inner(w)
    for top in range(6):
        p = lift(p, top, z)
        if top == 2:
            replace(p, 'S', lambda cmd: [('jump',x,2,cmd[2]), ('jump',v,y,x)])
        if top == 5:
            pair = [('S',top,v), ('F',top)]
            p += pair if z[top] else list(reversed(pair))
    replay(w, p, 5, [range(-2,6), (2,x,y,v,5)], z, sub(power(3),power(2)))


def parallel(w, z):
    x,y = 4,5
    p = lift(inner(w), 0, z)
    count = 0
    for i, cmd in enumerate(p,1):
        count += cmd[0] != 'jump'
        if count == 12:
            break
    a = lift(lift(p[:i],1,z),2,z)
    b = lift(lift(p[i:],x,z),y,z)
    p = lift(a+b,3,z)
    delta = (0,0)
    for j,v in enumerate((x,y),1):
        if not z[v]:
            delta = add(delta,power(4-j))
    replay(w, p, 3, [range(-2,4), (0,x,y,3)], z, delta)


if __name__ == '__main__':
    for test,n in [(direct,5), (restore,6), (parallel,6)]:
        count = 0
        for head in ('FS','SF','FF'):
            for middle in ('F'*10,'S'*10,'SF'*5,'FS'*5):
                w = head+middle+middle[::-1]+head[::-1]
                for z in product((0,1), repeat=n):
                    test(w,z)
                    count += 1
        print(test.__name__, count)
