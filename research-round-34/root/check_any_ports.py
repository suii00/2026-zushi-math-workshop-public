"""Marks for all noncomplete odd components on at least seven vertices."""

from functools import cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from check_six import children, cores, forward, groups
from check_all_five import table, verify

# These scores are half the scores in the general closure.
ROLES = ({"U": 0}, {"UD": 0, "UL": 0}, {"UCU": 1},
         {"UL": 1, "U": -1, "UD": -1},
         {"UC": 1, "D": -1, "U": -1, "UL": -1, "UD": -1, "UCU": -1},
         {"D": 1, "U": -1}, {"D": 0, "UC": 0, "UL": 0, "UCU": 0}, {"": 0})

# Reuse the local move search in check_six.cpp.
SUFFIX = r"""
constexpr int M=1<<18;
int val[M];
constexpr int digit[7]={0,1,2,3,4,7,11};
vector<pair<int,int>> options[8];

void trial(){
    fill_n(val,M,-30);
    for(int h:{4,1}){
        init(h);
        ports(full^p);  // changes the key for each board and threshold
        for(int i=0;i<117649;i++){
            int y=i,w=0,k=0;
            for(int j=0;j<6;j++){
                int t=y%7;
                y/=7;
                k|=t<<(j*3);
                w|=digit[t]<<(j*4);
            }
            if(val[k]>0)continue;
            if(top(w,0)&&top(w,1)&&top(w,2))val[k]=h==4?1:-1;
        }
    }
    // Transform one coordinate from a word to a group type at each step.
    for(int t=0;t<6;t++){
        int base=1<<(3*t);
        for(int i=0;i<M;i++)if(!(i&(7*base))){
            int z[8];
            for(int a=0;a<8;a++){
                z[a]=-30;
                for(auto [b,d]:options[a])z[a]=max(z[a],val[i+b*base]+d);
            }
            for(int a=0;a<8;a++)val[i+a*base]=z[a];
        }
    }
    int count=0;
    for(int i=0;i<M;++i)if(val[i]<0)++count;
    cout<<count;
    for(int i=0;i<M;++i)if(val[i]<0)cout<<" "<<i;
    cout<<endl;
}
} // namespace
int main(){
    n=7;
    full=127;
    p=1;
    for(auto& row:options){
        int sz;
        assert(std::cin>>sz && 0<sz && sz<=7);
        for(int i=0;i<sz;++i){
            int w,t;
            assert(std::cin>>w>>t);
            assert(0<=w && w<7 && -1<=t && t<=1);
            row.emplace_back(w,t);
        }
    }
    int count;
    assert(std::cin>>count && 0<count && count<=100);
    for(int i=0;i<count;++i){
        for(int j=1;j<=full;j*=2){
            assert(std::cin>>g[j]);
            assert(g[j]>0 && g[j]<=full && !(g[j]&j));
        }
        for(int j=1;j<=full;j*=2)for(int b=g[j];b;b&=b-1)
            assert(g[low(b)]&j);
        trial();
    }
}
"""


def check_groups(tmp):
    code = forward()
    assert code.count("{P,E,P}") == 1
    code = code.replace("{P,E,P}", "{P,A,P},{P,E,P}")
    # With the extra production, recheck the branch prices used by AllFive.md.
    outside = groups(children(tmp, "outside", code, "E,D"))
    verify(outside, table(tmp))
    rows = groups(children(tmp, "forward", code, "E,D,A"))
    assert len(rows) == 36
    from check_fan import GROUP
    for row in rows:
        assert any(all(row[GROUP.index(w)] >= 2*t for w, t in option.items())
                   for option in ROLES[:-1])


def tables(tmp, graphs):
    cpp = tmp / "seven.cpp"
    exe = tmp / "seven"
    src = Path(__file__).with_name("check_six.cpp").read_text(encoding="utf-8")
    cpp.write_text(src[:src.index("void check(")] + SUFFIX, encoding="utf-8")
    run(["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic",
         str(cpp), "-o", str(exe)], check=True)
    words = ("D", "U", "UC", "UD", "UL", "UCU", "")
    lines = []
    for row in ROLES:
        lines.append(str(len(row)))
        lines.extend(f"{words.index(w)} {t}" for w, t in row.items())
    lines.append(str(len(graphs)))
    lines.extend(" ".join(map(str, g)) for g in graphs)
    log = run([str(exe)], input="\n".join(lines) + "\n", stdout=PIPE,
              text=True, check=True).stdout.splitlines()
    bad = {}
    for g, line in zip(graphs, log, strict=True):
        count, *vals = map(int, line.split())
        assert count == len(vals) == len(set(vals))
        assert all(0 <= x < 8**6 for x in vals)
        bad[g] = [tuple((x >> (3*j)) & 7 for j in range(6)) for x in vals]
    return bad


@cache
def label(g, p):
    """Put p first, then retain a permutation for the variable names."""
    def encode(order):
        return tuple(sum(1 << i for i, y in enumerate(order) if g[x] & (1 << y))
                     for x in order)
    return min((encode((p, *q)), (p, *q))
               for q in permutations([x for x in range(7) if x != p]))


def forms(core):
    for k in (1, 3, 5):
        for h in core[k]:
            for p in range(k):
                for a, b in combinations_with_replacement(range(k), 2):
                    splits = []
                    for t in range(8-k):
                        d = list(h) + [0]*(7-k)
                        for start, path in ((a, range(k, k+t)), (b, range(6, k+t-1, -1))):
                            x = start
                            for y in path:
                                d[x] |= 1 << y
                                d[y] |= 1 << x
                                x = y
                        g, order = label(tuple(d), p)
                        ends = (k+t-1 if t else a, k+t if t < 7-k else b)
                        splits.append((g, order, ends))
                    yield k, p, splits


def relations(k, p, splits, bad):
    for t, (g, order, ends) in enumerate(splits):
        # Old vertices and the prefix use their indices. The last vertex
        # of the suffix (nearest to b) uses name 7, the next one 8, etc.
        for z in ends:
            axis = [v if v < k+t else 13-v for v in order[1:] if v != z]
            patterns = set()
            for row in bad[g]:
                dic = dict(zip(order[1:], row, strict=True))
                if z != p and dic[z] == 7:
                    continue  # the attached branch is nonempty
                patterns.add(tuple(dic[v] for v in order[1:] if v != z))
            yield axis, patterns


def common(k, p, splits, bad):
    """Enumerate assignments compatible with failure at both ends of every split."""
    columns = []
    pool = list(relations(k, p, splits, bad))
    assigned = set()
    while pool:
        if any(not patterns for _, patterns in pool):
            return []
        # The order of the intersections has no effect on the result.
        def rank(i):
            axis, patterns = pool[i]
            return len(patterns) * 8**(6-len(set(axis) & assigned))

        axis, patterns = pool.pop(min(range(len(pool)), key=rank))
        same = [v for v in axis if v in assigned]
        table = {}
        for row in patterns:
            key = tuple(row[axis.index(v)] for v in same)
            table.setdefault(key, []).append(row)
        assigned.update(axis)
        columns.append((same, axis, table))

    def visit(curr, rem):
        if not rem:
            yield curr
            return
        same, axis, table = rem[0]
        for row in table.get(tuple(curr[z] for z in same), []):
            values = dict(zip(axis, row, strict=True))
            assert all(curr[v] == values[v] for v in set(curr) & values.keys())
            yield from visit(curr | values, rem[1:])
    return list(visit({}, columns))


@cache
def can_finish(mid, mask, words, refill, goal):
    if not refill and not any(words):
        return goal <= mask.bit_count() < 9
    for j, word in enumerate(words):
        if not word:
            continue
        tail = words[:j] + (word[1:],) + words[j+1:]
        v = 1 << (j if j < mid else j+1)
        if word[0] == "U":
            if not mask & v and can_finish(mid, mask | v, tail, refill, goal):
                return True
        elif mask & v:
            if word[0] == "L":
                if can_finish(mid, mask ^ v, tail, refill, goal):
                    return True
            else:
                for w in (v >> 1, v << 1):
                    if 1 <= w < 512 and bool(mask & w) == (word[0] == "C"):
                        if can_finish(mid, mask ^ v ^ w, tail, refill, goal):
                            return True
    if refill and not mask & (1<<mid) and can_finish(mid, mask | (1<<mid), words, False, goal):
        return True
    for k in range(7):
        if ((mask >> k) & 7) in (3, 6):
            if can_finish(mid, mask ^ (7 << k), words, refill, goal):
                return True
    return False


def works(mid, row):
    single = 511 ^ (1 << mid)
    double = (single ^ (1 << (mid-1)), single ^ (1 << (mid+1)))
    initial = ((False, (single,)), (False, double), (True, double))
    for words in product(*(ROLES[t] for t in row)):
        score = sum(ROLES[t][w] for t, w in zip(row, words, strict=True))
        if score < -1:
            continue
        goal = 1 if score >= 1 else 5
        if all(any(can_finish(mid, m, words, refill, goal) for m in masks)
               for refill, masks in initial):
            return True
    return False


def nine(a):
    assert set(a) == set(range(1, 13))
    bare = longer = False
    for mid in (4, 3, 5, 2, 6):
        row = tuple(a[v] for v in range(mid, 0, -1)) + tuple(a[v] for v in range(7, 15-mid))
        if not bare:
            bare = works(mid, row)
        if not longer:
            longer = (all(works(mid, (i,) + row[1:]) for i in range(7)) or
                      all(works(mid, row[:-1] + (i,)) for i in range(7)))
        if bare and longer:
            return True
    return False


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    core = cores()
    closed = {label(g, p)[0] for g in core[7] for p in range(7)}
    variants = list(forms(core))
    opened = {g for _, _, splits in variants for g, _, _ in splits}
    with TemporaryDirectory() as d:
        tmp = Path(d)
        check_groups(tmp)
        print("rooted cores", len(closed), len(variants), len(opened), flush=True)
        bad = tables(tmp, sorted(closed | opened))
    assert all(not bad[g] for g in closed)
    print("open, local misses", len(opened), sum(len(bad[g]) for g in opened), flush=True)
    for k in (1, 3, 5):
        failed = [a for size, p, splits in variants if size == k
                  for a in common(size, p, splits, bad)]
        print("old, residual", k, len(failed), flush=True)
        assert (k, len(failed)) in ((1, 65), (3, 0), (5, 0))
        for a in failed:
            assert nine(a)
    print("verified all splits and the nine vertices")


if __name__ == "__main__":
    main()
