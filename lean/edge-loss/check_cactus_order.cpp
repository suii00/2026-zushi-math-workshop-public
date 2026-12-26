// Exact orders of equality in the cactus bound. See CactusOrder.md.
#define CHECK_CACTUS_ORDER
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"

namespace {
#ifdef CHECK_CACTUS_UNIQUE
constexpr int limit = 49;
#else
constexpr int limit = 40;
#endif

struct Bound {
    Profile p;
    int n; // lower bound on order, with the correct parity
};
using Bounds = vector<Bound>;

bool below(const Bound &a, const Bound &b) {
    return a.n <= b.n && a.n % 2 == b.n % 2 && weaker(a.p,b.p);
}

bool has(const Bounds &f, const Bound &z) {
    for (const auto &p : f) if (below(p,z)) return true;
    return false;
}

void keep(Bounds &f, const Bound &z) {
    if (has(f,z)) return;
    erase_if(f,[&](const auto &p) { return below(z,p); });
    f.push_back(z);
}

Bound merge(const Bound &a, const Bound &b) {
    return {merge_at_root(a.p,b.p),a.n+b.n};
}

// Extra lower bounds found by trying the remaining short cycles. These
// need not be realizable: every output still has to pass a coverage test.
Bounds seeds() {
    static_assert(N == 44);
    Bounds r;
    auto put = [&](int n, const array<int,N> &v) {
        Profile p;
        p.t = 0;
        p.v = v;
        r.push_back({p,n});
    };
    constexpr int x = missing;
    put(8, {x,x, -2,-2, 3,3, 3,3, 3,3, 3,3, -2,-2, 3,3,
            -2,-2, 3,3, 3,3, 3,3, 3,3, 3,3, -2,-2, 3,-2,
            3,-7, x,x, -2,-2, 1,1,-4,6,6,6});
    put(11,{x,x, 1,1, 1,1, 1,1, 1,1, 1,1, -4,-4, 6,6,
            -4,-4, 1,1, 6,6, 6,6, 1,1, 1,1, 1,1, 1,1,
            1,-4, x,x, 1,1, 2,7,2,2,2,2});
    put(31,{x,x, 1,1, 1,1, 1,1, 1,1, 1,1, 1,1, 1,1,
            1,1, 1,1, 1,1, 1,1, 1,1, 1,1, 1,1, 1,1,
            1,1, 1,1, 1,1, 2,2,2,2,2,2});
    return r;
}

bool family(Bounds &f) {
    const Bound e{leaf(),1};
    const Twin twin;
    const auto extra = seeds();
    Bounds paths, branches;
    for (Bound p = e; p.n <= limit && !has(paths,p); p = merge(e,p))
        paths.push_back(p);
    if (!has(paths,e)) return false;
    for (const auto &p : paths) if (p.n < limit && !has(paths,merge(e,p))) return false;

    // Ascending order is enough since all operands of a merge are smaller.
    // A weaker twin produced later can replace an earlier one only at the
    // same order, before it is used in any merge.
    size_t count = 0, even = 0;
    for (int n = 1; n <= limit; ++n) {
        Bounds next;
        auto use = [&](const Bound &p) {
            if (!has(f,p)) keep(next,p);
        };
        if (n == 1) use(e);
        for (const auto &q : extra) if (q.n == n) use(q);
        for (const auto &p : f) {
            for (const auto *group : {&f,&branches}) {
                for (const auto &q : *group) if (p.n + q.n == n) {
                    use(merge(p,q));
                    ++count;
                }
            }
            for (const auto &q : paths) if (p.n + q.n + 1 == n) {
                use({cycle(p.p,q.p),n});
                ++count;
            }
        }
        for (const auto &p : next) {
            f.push_back(p);
            keep(branches,{twin(p.p),n+2});
        }
    }
    if (!has(f,e)) return false;
    for (const auto &a : f) {
        if (a.n < 1 || a.n > limit) return false;
        if (a.p.v[0] != missing && (a.n != 1 || !weaker(e.p,a.p) || !weaker(a.p,e.p)))
            return false;
        if (!has(branches,{twin(a.p),a.n+2})) return false;
        if (a.n % 2 == 0) {
            ++even;
            if (!a.p.good1()) return false;
        }
    }
    cout << "profiles " << f.size() << " even " << even << " paths " << paths.size()
         << " twin " << branches.size() << " merges " << count << '\n';
    return true;
}

#ifdef CHECK_CACTUS_UNIQUE
#include "cactus_contexts.hpp"
#endif

// A letter is 2*profile_id + bit. The bit marks a selected vertex
// in a maximum independent set of the positive-weight cycle vertices.
using Row = vector<int>;
using Rows = set<Row>;

struct Cycles {
    const Bounds &f;
    Bounds attachable;
    size_t probes = 0, short_rows = 0, checks = 0;

#ifdef CHECK_CACTUS_UNIQUE
    Contexts contexts;
    Bounds optional, declined;
    size_t shortcuts = 0;

    explicit Cycles(const Bounds &family) : f(family), contexts(family) {}

    bool enough(const Bound &z) const { return contexts.clean(z); }

    // As in CactusParity.md, the ordinary opposite arm may force t=0
    // before the arm containing the excluded vertex is attached.
    bool joins_optional(const Bound &q) {
        if (has(optional,q)) return true;
        for (const auto &r : declined) if (below(q,r)) return false;
        for (const auto &p : f) if (!p.p.t && p.n + q.n <= limit) {
            if (!enough(merge(p,q))) {
                declined.push_back(q);
                return false;
            }
        }
        keep(optional,q);
        return true;
    }
#else
    explicit Cycles(const Bounds &family) : f(family), attachable(family) {}
    bool enough(const Bound &z) const { return has(f,z); }
#endif

    const Bound &at(int letter) const { return f[letter/2]; }

    // Nominally exclude the root from the independence-number calculation.
    // If its terminal vacancy is unknown, reserve two moves to restore
    // the cut edge after the entire cycle has been assembled.
    Bound excluded(int letter) const {
        const auto &p = at(letter);
        return {lift_B(p.p,p.p.t),p.n};
    }

    // Only test parents within the bound on total order.
    bool joins_any_parent(const Bound &q) {
        if (q.n >= limit || has(attachable,q)) return true;
        ++probes;
        for (const auto &p : f)
            if (p.n + q.n <= limit && !enough(merge(p,q))) return false;
        keep(attachable,q);
        return true;
    }

    // Read an interval from i towards j. The resulting root is at j.
    Bound arm(const Row &u, int i, int j, bool exclude_start) const {
        auto p = exclude_start ? excluded(u[i]) : at(u[i]);
        while (i != j) {
            i += i < j ? 1 : -1;
            p = merge(at(u[i]),p);
        }
        return p;
    }

    // Adjacent letters whose intervals of length one and two do not
    // already give a universal attachment. Consecutive 1s are forbidden.
    Rows pairs() {
        int n = static_cast<int>(f.size());
        vector<vector<bool>> bad(n,vector<bool>(n,false));
        for (int i = 0; i < n; ++i) {
            auto a = excluded(2*i);
            if (joins_any_parent(a)) continue;
            for (int j = 0; j < n; ++j) if (a.n + f[j].n < limit)
                bad[i][j] = !joins_any_parent(merge(f[j],a));
        }
        Rows result;
        for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
            if (bad[i][j] && bad[j][i]) result.insert({2*i,2*j});
            if (bad[i][j] && f[j].p.t) result.insert({2*i,2*j+1});
            if (f[i].p.t && bad[j][i]) result.insert({2*i+1,2*j});
        }
        return result;
    }

    int size_bound(const Row &u) const {
        int n = 0;
        for (int z : u) n += at(z).n;
        return n;
    }

    Rows extend(const Rows &rows, const vector<Row> &following) {
        Rows result;
        for (const auto &u : rows) for (int z : following[u.back()]) {
            if (size_bound(u) + at(z).n >= limit) continue;
            Row v(u.begin()+1,u.end());
            v.push_back(z);
            if (!rows.contains(v)) continue;
            v.insert(v.begin(),u.front());
            int j = static_cast<int>(v.size()) - 1;
            if (!(v.front() & 1) && joins_any_parent(arm(v,0,j,true))) continue;
            if (!(v.back() & 1) && joins_any_parent(arm(v,j,0,true))) continue;
            result.insert(std::move(v));
        }
        return result;
    }

    // Weighted path independence number on the half-open range [i,j).
    int weight(const Row &u, int i, int j) const {
        int prev = 0, best = 0;
        for (; i < j; ++i) {
            int z = max(best,prev+at(u[i]).p.t);
            prev = best;
            best = z;
        }
        return best;
    }

    // Check the whole remaining word as the interior of a cycle. The
    // entry vertex has profile p, with t_p=a. It is not a letter of u.
    bool complete(const Row &u, int a) {
        int m = static_cast<int>(u.size());
        int avoid = weight(u,0,m);
        int opt = max(avoid,a+weight(u,1,m-1));
        int t = opt-avoid;
        int chosen = t;
        for (int letter : u) chosen += letter & 1;
        if (chosen != opt || (t && ((u.front() | u.back()) & 1))) return true;
        ++short_rows;
        bool exchange = m == 3 && a && at(u[0]).p.t && at(u[1]).p.t && at(u[2]).p.t;
#ifdef CHECK_CACTUS_UNIQUE
        for (int i = 0; i < m; ++i) if (!(u[i] & 1)) {
            if ((i+1 < m && (!a || arm(u,i+1,m-1,false).p.t) && joins_optional(arm(u,i,0,true))) ||
                (i > 0 && (!a || arm(u,i-1,0,false).p.t) && joins_optional(arm(u,i,m-1,true)))) {
                ++shortcuts;
                return true;
            }
        }
#endif
        Bounds single;
        vector<pair<Bound,Bound>> split;
        for (int i = 0; i < m; ++i) if (exchange || !(u[i] & 1)) {
            // Exclude i. Cut either of its incident cycle edges.
            if (i == 0) single.push_back(arm(u,0,m-1,true));
            else split.emplace_back(arm(u,i-1,0,false),arm(u,i,m-1,true));
            if (i == m-1) single.push_back(arm(u,m-1,0,true));
            else split.emplace_back(arm(u,i,0,true),arm(u,i+1,m-1,false));
        }
        const Bound whole[2] = {arm(u,0,m-1,false),arm(u,m-1,0,false)};
        int sum = size_bound(u);
        for (const auto &p : f) if (p.p.t == a && p.n + sum <= limit) {
            ++checks;
            Bound z{Profile{},p.n+sum};
            // Each proposed profile now refers to the same independence
            // number. Set t to the TRUE value even in the exchange case.
            auto use = [&](const Bound &q) {
                z.p = max_v(z.p,q.p,t);
                return enough(z);
            };
            bool done = false;
            for (const auto &q : single) if (use(merge(p,q))) {
                done = true;
                break;
            }
            if (done) continue;
            for (const auto &[q,r] : split) {
                if (use(merge(merge(p,q),r)) ||
                    use(merge(merge(p,r),q))) {
                    done = true;
                    break;
                }
            }
            if (done) continue;
            // No excluded vertex. Instead cut at the entry and pay for
            // repair whenever the entry might be occupied.
            for (const auto &q : whole) {
                auto tree = merge(p,q);
                int delta = tree.p.t - t;
                if (delta < 0 || delta > 1) return false;
                if (use({lift_B(tree.p,delta),tree.n})) {
                    done = true;
                    break;
                }
            }
            if (!done) return false;
        }
        return true;
    }

    bool check() {
#ifdef CHECK_CACTUS_UNIQUE
        if (!contexts.prepare() || !contexts.check()) return false;
        for (size_t i = 0; i < f.size(); ++i)
            if (!contexts.marked[i]) attachable.push_back(f[i]);
#endif
        auto rows = pairs();
        vector<Row> following(2*f.size());
        for (const auto &u : rows) following[u[0]].push_back(u[1]);
        for (int m = 2; m <= limit; ++m) {
            cout << "length " << m << " unresolved " << rows.size() << '\n';
            if (rows.empty()) break;
            for (const auto &u : rows) {
                // Covered by the cycle and twin operations in family().
                auto bare = [&](int letter) { return at(letter).p.v[0] != missing; };
                if (all_of(u.begin(),u.end(),bare)) continue;
                if (m == 3 && bare(u[0]) && bare(u[2])) continue;
                if (Row(u.rbegin(),u.rend()) < u) continue;
                for (int a : {0,1}) if (!complete(u,a)) return false;
            }
            if (m == limit) return false;
            rows = extend(rows,following);
        }
        cout << "probes " << probes << " right_profiles " << attachable.size()
             << " rows_by_entry_bit " << short_rows << " entry_checks " << checks << '\n';
        // Independently recheck the final family of right-hand inputs.
        for (const auto &q : attachable) for (const auto &p : f)
            if (p.n + q.n <= limit && !enough(merge(p,q))) return false;
#ifdef CHECK_CACTUS_UNIQUE
        cout << "optional_right " << optional.size() << " shortcuts " << shortcuts << '\n';
        for (const auto &q : optional) for (const auto &p : f)
            if (!p.p.t && p.n + q.n <= limit && !enough(merge(p,q))) return false;
#endif
        return rows.empty();
    }
};


} // namespace

int main() {
    build_rules();
    cout << "rules " << single_rules.size() << ' ' << double_rules.size() << '\n';
    Bounds f;
    if (!family(f)) return 1;
    Cycles cycles(f);
    return cycles.check() ? 0 : 1;
}
