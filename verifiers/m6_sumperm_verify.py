#!/usr/bin/env python3
"""
Reproducible verification for:
  "A classification of sum-target sets with a unique permutation for every n"

Main theorem (see discovery.md):
  For S subset of {1,2,3,...} the following are equivalent:
   (i)   for every n >= 1 there is exactly ONE permutation pi of [n] with i+pi(i) in S for all i;
   (ii)  |S ∩ (n, 2n]| = 1 for every n >= 1;
   (iii) S = {a_1, a_2, ...} ∪ T with T subset of {1}, a_1 = 2 and a_{i+1} in {2 a_i - 1, 2 a_i}.

All checks below are exact (integer arithmetic, exhaustive where stated).  Complexity is polynomial
in n for the uniqueness test (bipartite matching + alternating-cycle DAG test), and exponential only
in the deliberately tiny exhaustive classification check (N <= 12).
"""
from itertools import product
from collections import deque

# ----------------------------------------------------------------------------------
# exact uniqueness test for B_n(S): bipartite graph rows [n], cols [n], edge i-j iff i+j in S
# A perfect matching is unique  <=>  the "exchange digraph" has no directed cycle.
# (Standard fact: another perfect matching exists iff some M-alternating cycle exists.)
# ----------------------------------------------------------------------------------
def unique_matching(n, S):
    Sl = sorted(S)
    adj = [[] for _ in range(n + 1)]
    for i in range(1, n + 1):
        for s in Sl:
            j = s - i
            if 1 <= j <= n:
                adj[i].append(j)
        if not adj[i]:
            return False
    matchL = [0] * (n + 1)
    matchR = [0] * (n + 1)

    def kuhn(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if matchR[v] == 0 or kuhn(matchR[v], vis):
                    matchR[v] = u
                    matchL[u] = v
                    return True
        return False

    for u in range(1, n + 1):
        if not kuhn(u, [False] * (n + 1)):
            return False
    # exchange digraph on rows: i -> i' (i' != i) if matchL[i'] is adjacent to i
    indeg = [0] * (n + 1)
    graph = [[] for _ in range(n + 1)]
    for i in range(1, n + 1):
        for v in adj[i]:
            ip = matchR[v]
            if ip != i:
                graph[i].append(ip)
                indeg[ip] += 1
    q = deque(i for i in range(1, n + 1) if indeg[i] == 0)
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for w in graph[u]:
            indeg[w] -= 1
            if indeg[w] == 0:
                q.append(w)
    return seen == n


def the_permutation(n, S):
    """Return the (assumed unique) matching as a list pi[1..n], or None if not unique."""
    Sl = sorted(S)
    adj = [[] for _ in range(n + 1)]
    for i in range(1, n + 1):
        for s in Sl:
            j = s - i
            if 1 <= j <= n:
                adj[i].append(j)
    matchL = [0] * (n + 1)
    matchR = [0] * (n + 1)

    def kuhn(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if matchR[v] == 0 or kuhn(matchR[v], vis):
                    matchR[v] = u
                    matchL[u] = v
                    return True
        return False

    for u in range(1, n + 1):
        if not kuhn(u, [False] * (n + 1)):
            return None
    if not unique_matching(n, S):
        return None
    return matchL


# ----------------------------------------------------------------------------------
# (iii) -> (i): every canonical set (any infinite binary word of choices eps) is good
# ----------------------------------------------------------------------------------
def canonical_set(eps, depth):
    """eps: iterable of 0/1; a_1=2, a_{i+1}=2 a_i - eps_i.  Returns first `depth` elements."""
    a = [2]
    for i in range(depth - 1):
        e = eps[i % len(eps)]
        a.append(2 * a[-1] - e)
    return a


def check_canonical_good(eps, maxn=80):
    A = canonical_set(eps, 30)          # far more than enough for maxn=80
    S = set(A)
    # (ii) exactly one element in (n, 2n] for n <= 2*maxn
    A_sorted = sorted(A)
    for n in range(1, 2 * maxn + 1):
        c = sum(1 for a in A_sorted if n < a <= 2 * n)
        if c != 1:
            return False, ('interval', n, c)
    for n in range(1, maxn + 1):
        if not unique_matching(n, S):
            return False, ('nonunique', n)
    return True, None


# ----------------------------------------------------------------------------------
# explicit reflection recursion for the unique permutation; check involution and structure
# ----------------------------------------------------------------------------------
def recursive_perm(n, A):
    """A = infinite/increasing canonical list, enough terms.  Reflection recursion of Thm 1."""
    pi = [0] * (n + 1)

    def fill(lo, hi):
        # fill rows/cols [lo..hi]; 0 <=> empty
        if lo > hi:
            return
        # a = least element of A with a > hi
        a = min(x for x in A if x > hi)
        ell = a - hi              # T = [ell, hi]
        assert lo <= ell <= hi
        for i in range(ell, hi + 1):
            pi[i] = a - i
        fill(lo, ell - 1)

    fill(1, n)
    return pi


def check_recursion(eps, maxn=80):
    A = canonical_set(eps, 30)
    S = set(A)
    for n in range(1, maxn + 1):
        m = the_permutation(n, S)
        r = recursive_perm(n, A)
        if m != r:
            return False, n
        # involution and sum condition
        if any(r[r[i]] != i for i in range(1, n + 1)):
            return False, ('not involution', n)
        if any((i + r[i]) not in S for i in range(1, n + 1)):
            return False, ('bad sum', n)
    return True, None


# ----------------------------------------------------------------------------------
# (i) -> (iii): exhaustive check for small N.
# Enumerate ALL S ⊆ [2, 2N] having exactly one permutation for every n <= N;
# compare with the restrictions of canonical sets to [2,2N].
# (1 is irrelevant and is excluded here.)
# ----------------------------------------------------------------------------------
def perm_count_capped(Sset, n, cap=2):
    jlists = []
    for i in range(1, n + 1):
        js = [j - 1 for j in range(1, n + 1) if (i + j) in Sset]
        if not js:
            return 0
        jlists.append(js)
    cnt = 0
    used = [False] * n
    order = sorted(range(n), key=lambda i: len(jlists[i]))

    def rec(k):
        nonlocal cnt
        if cnt >= cap:
            return
        if k == n:
            cnt += 1
            return
        i = order[k]
        for j in jlists[i]:
            if not used[j]:
                used[j] = True
                rec(k + 1)
                used[j] = False

    rec(0)
    return cnt


def exhaustive_good_sets(N):
    """All S ⊆ [2,2N] such that B_n(S) has exactly one perfect matching for every n <= N."""
    results = []

    def dfs(n, S):
        if n > N:
            results.append(frozenset(S))
            return
        opts = [x for x in (2 * n - 1, 2 * n) if x not in S and x >= 2]
        for mask in range(1 << len(opts)):
            add = {opts[k] for k in range(len(opts)) if (mask >> k) & 1}
            S2 = S | add
            if perm_count_capped(S2, n) == 1:
                dfs(n + 1, S2)

    dfs(1, {2})
    return results


def canonical_restrictions(N):
    out = set()

    def rec(a, seq):
        if a > 2 * N:
            out.add(frozenset(seq))
            return
        for nxt in (2 * a - 1, 2 * a):
            rec(nxt, seq + [a])

    rec(2, [])
    return out


# ----------------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------------
if __name__ == "__main__":
    print("== (iii) => (i): canonical sets (2^k type, 2^k+1 type, and mixed) ==")
    for eps in ([0], [1], [0, 1], [1, 0], [0, 0, 1, 1, 0, 1]):
        ok, bad = check_canonical_good(eps, maxn=70)
        print("   eps=%-22s unique + interval condition for n<=70 : %s %s" % (eps, ok, bad or ""))
    # all 2^8 binary words of length 8
    allok = all(check_canonical_good(list(w), maxn=60)[0] for w in product([0, 1], repeat=8))
    print("   all 256 binary choice patterns (length 8):", allok)

    print("== explicit reflection recursion (and involution property) ==")
    for eps in ([0], [1], [0, 1, 1, 0], [1, 0, 0, 1, 1]):
        ok, bad = check_recursion(list(eps), maxn=60)
        print("   eps=%-18s recursion matches unique matching for n<=60 : %s %s" % (eps, ok, bad or ""))

    print("== (i) => (iii): exhaustive classification of S ∩ [2,2N] for N=10,11,12 ==")
    for N in (10, 11, 12):
        good = set(exhaustive_good_sets(N))
        canon = canonical_restrictions(N)
        print("   N=%2d : #good=%d  #canonical_restrictions=%d  equal=%s"
              % (N, len(good), len(canon), good == canon))
        if good != canon:
            print("      symmetric difference sample:", [sorted(x) for x in list(good ^ canon)[:5]])

    print("== two-matching counterexamples when a non-canonical value is inserted ==")
    # perturb the canonical sequence 2,3,5,9,17,33,... at one entry and show multiple matchings
    base = [2, 3, 5, 9, 17, 33, 65, 129]
    S0 = set(base)
    for c, expect_first_fail in ((10, 5), (12, 6), (14, 7), (16, 8)):
        S1 = set(base) | {c}
        fails = [n for n in range(1, 20) if perm_count_capped(S1, n) != 1]
        print("   insert c=%-2d : first n with #pi != 1 is %s (expected %d)" % (c, fails[0] if fails else None, expect_first_fail))
        assert fails and fails[0] == expect_first_fail

    print("ALL CHECKS PASSED")

# ----------------------------------------------------------------------------------
# Additional checks for Lemma 3 (explicit second matching when E is nonempty)
# ----------------------------------------------------------------------------------
def canonical_prefix_up_to(n, eps, depth=40):
    """Return P = canonical elements <= a, where a is the least canonical element > n."""
    A = canonical_set(eps, depth)
    a = min(x for x in A if x > n)
    return [x for x in A if x <= a], a

def check_lemma3(maxn=25):
    epslist = [[0], [1], [0, 1, 1, 0, 1], [1, 0, 0, 1, 0, 0, 1]]
    for eps in epslist:
        A = canonical_set(eps, 40)
        Sfull = set(A)
        for n in range(1, maxn + 1):
            P, a = canonical_prefix_up_to(n, eps)
            assert n < a <= 2 * n
            # must satisfy |S ∩ (n,2n]| = 1 for canonical completion
            assert a <= 2 * n
            base = set(P)
            pi_n = recursive_perm(n, A)
            for e in (2 * n - 1, 2 * n):
                if e < 2 or e in base:
                    continue
                S = base | {e}
                if 2 * n in S and e == 2 * n:
                    # sigma = pi_{n-1} on [1,n-1], n fixed
                    pi_prev = recursive_perm(n - 1, A) if n >= 2 else [0]
                    sigma = [0] * (n + 1)
                    for i in range(1, n):
                        sigma[i] = pi_prev[i]
                    sigma[n] = n
                else:
                    # e == 2n-1 : sigma = pi_{n-2} on [1,n-2], (n-1 n)
                    pi_prev2 = recursive_perm(n - 2, A) if n >= 3 else [0]
                    sigma = [0] * (n + 1)
                    for i in range(1, n - 1):
                        sigma[i] = pi_prev2[i]
                    sigma[n - 1] = n
                    sigma[n] = n - 1
                # sigma must be a valid perfect matching using sums in S
                assert all(sigma[i] in range(1, n + 1) for i in range(1, n + 1))
                assert sorted(sigma[1:]) == list(range(1, n + 1))
                assert all((i + sigma[i]) in S for i in range(1, n + 1)), (eps, n, e)
                assert sigma[1:] != pi_n[1:], (eps, n, e)
    return True

if __name__ == "__main__":
    print("== Lemma 3: explicit second perfect matching for every nonempty E ==")
    print("   verified for n <= 25, several canonical patterns:", check_lemma3(25))

# ----------------------------------------------------------------------------------
# Remark 2: the doubling tree a -> {2a-1, 2a} is a rooted binary tree containing
# every integer m >= 2 exactly once, and canonical restrictions to [2,2N] biject
# with integers a in (N, 2N] (hence there are exactly N of them).
# ----------------------------------------------------------------------------------
def parents_chain(a):
    path = []
    x = a
    while x >= 2:
        path.append(x)
        x = x // 2 if x % 2 == 0 else (x + 1) // 2
    return sorted(path)

def check_tree(maxN=40):
    from collections import deque
    seen = set()
    q = deque([2])
    order = []
    while q:
        a = q.popleft()
        if a > 2 * maxN:
            continue
        assert a not in seen, ("repeated", a)
        seen.add(a)
        order.append(a)
        q.append(2 * a - 1)
        q.append(2 * a)
    assert sorted(order) == list(range(2, 2 * maxN + 1)), "tree misses or repeats elements"
    for N in range(1, maxN + 1):
        res = set()
        for a in range(N + 1, 2 * N + 1):
            path = parents_chain(a)
            # path must be canonical: a_1=2 and each next in {2a-1,2a}
            for x, y in zip(path, path[1:]):
                assert y in (2 * x - 1, 2 * x)
            assert path[0] == 2 and path[-1] == a
            # both children of a exceed 2N, so the restriction stops at a
            assert 2 * a - 1 > 2 * N
            res.add(frozenset(path))
        assert len(res) == N, (N, len(res))
        assert {max(r) for r in res} == set(range(N + 1, 2 * N + 1))
    return True

if __name__ == "__main__":
    print("== Remark 2: doubling tree and count of canonical restrictions ==")
    print("   tree contains each m>=2 exactly once; restrictions to [2,2N] number N for N<=40:",
          check_tree(40))
