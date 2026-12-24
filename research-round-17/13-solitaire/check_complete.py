"""Exact Fool's Solitaire by enumerating jumps on S(K_{r,t}).
Rows within the part of size t are interchangeable. Standard Python only.
"""
from functools import lru_cache


def exact(r,t):
    # P pegs are bits 0..r-1 of p. Row j stores the r pegs on
    # incident subdivision vertices, and bit r for q_j itself.
    Q = 1 << r
    R = Q - 1
    full = Q | R
    bits = [1 << i for i in range(r)]

    @lru_cache(None)
    def opt(p,rows):
        best = 0
        for j, row in enumerate(rows):
            if j and row == rows[j-1]:
                continue
            def single(z, new_p=p):
                updated = list(rows)
                updated[j] = z
                return opt(new_p, tuple(sorted(updated)))

            for b in bits:
                if not row & b:
                    continue
                # Jump over y_{ij} in either direction
                if bool(p & b) != bool(row & Q):
                    best = max(best, single(row ^ b ^ Q, p ^ b))
                # Jump over q_j into another subdivision hole in row j
                if row & Q:
                    for c in bits:
                        if not row & c:
                            best = max(best, single(row ^ b ^ Q ^ c))
                # Jump over p_i into a subdivision hole in column i
                if p & b:
                    for k, dest in enumerate(rows):
                        if not dest & b and (not k or dest != rows[k-1]):
                            nxt = list(rows)
                            nxt[j] ^= b
                            nxt[k] ^= b
                            best = max(best, opt(p ^ b, tuple(sorted(nxt))))
        if not best:
            best = bin(p).count('1') + sum(bin(x).count('1') for x in rows)
        return best

    ans = max(opt(R ^ 1, (full,)*t), opt(R, (R,)+(full,)*(t-1)),
              opt(R, (full ^ 1,)+(full,)*(t-1)))
    opt.cache_clear()
    return ans


if __name__ == '__main__':
    for r,tmax in [(2,9),(3,6),(4,4)]:
        for t in range(r,tmax+1):
            f = exact(r,t)
            target = r*t - ((t+1)//3 if r==2 else (t-r+2)//2)
            print(f"r={r} t={t} F={f} predicted={target}",flush=True)
            assert f == target
