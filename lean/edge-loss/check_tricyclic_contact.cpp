// A tricyclic core entered next to a junction. See TricyclicContact.md.
#ifdef CHECK_RANK_FOUR_ROWS
#include "rank_three_rows.hpp"
#endif
#define CHECK_CACTUS_LOCAL
#include "check_cactus_all.cpp"

namespace {
bool many(const Profile &p) { return p.v[0] == missing; }

Profile two_orders(const Profile &p, const Profile &q, const Profile &r) {
    auto z = merge_at_root(merge_at_root(p,q),r);
    return max_v(z,merge_at_root(merge_at_root(p,r),q),z.t);
}

// Reserve two jumps if the endpoint might be occupied.
Profile paid(const Profile &p) {
    return max_v(drop_full(p),shift_v(p,-2),p.t);
}

// Four-cycle on bipartition {1,2} and {4,8}, vertices encoded as bits.
// Both vertices of the first part are external ports.
Profile square_ports() {
    Profile z;
    z.t = 0;
    for (int i = 0; i < W; ++i) {
        set<int> states{15};
        auto close_internal = [&]() {
            vector<int> todo(states.begin(),states.end());
            while (!todo.empty()) {
                int s = todo.back();
                todo.pop_back();
                for (int a : {1,2,4,8}) for (int b : {1,2,4,8}) if ((a <= 2) != (b <= 2)) {
                    int c = (a <= 2 ? 3 : 12) ^ a;
                    if ((s&a) && (s&b) && !(s&c) && states.insert(s^a^b^c).second)
                        todo.push_back(s^a^b^c);
                }
            }
        };
        for (char w : words[i]) {
            close_internal();
            set<int> out;
            for (int s : states) for (int a : {1,2}) for (int b : {4,8}) {
                if ((w == 'C' && !(s&a)) || (w == 'D' && (s&a))) out.insert(s^a);
                if ((w == 'L' && (s&a) && !(s&b)) || (w == 'U' && (s&a) && (s&b)))
                    out.insert(s^a^b);
            }
            states = std::move(out);
        }
        close_internal();
        for (int s : states) if (!(s&3) || !(s&12)) {
            int g = 4 + 5*(__builtin_popcount(s)-2);
            z.v[2*i] = max(z.v[2*i],g);
            if (!(s&3)) z.v[2*i+1] = max(z.v[2*i+1],g);
        }
    }
    z.normalize();
    return z;
}

// h = 0. When b = 1 and r = 0, also cut at p after assembling H.
Family avoid_q(const Family &f) {
    Family right, result;
    for (const auto &u : f) add_ac(right,paid(u));
    for (int kind : {0,1,2}) {
        Family ps, rs;
        for (const auto &p : f) if ((many(p) ? p.t : 2) == kind) add_ac(ps,p);
        for (const auto &p : ps) for (const auto &s : f) if (many(s))
            add_ac(rs,merge_at_root(p,s));
        for (bool multi : {false,true}) {
            Family qs, direct, base, inner, via;
            for (const auto &q : f) if (many(q) == multi) add_ac(qs,q);
            for (const auto &r : rs) for (const auto &q : qs) {
                auto z = shift_v(merge_at_root(r,paid(q)),q.t*(1-r.t));
                z.t = r.t;
                if (!q.t || r.t) add_ac(result,z);
                else add_ac(direct,z);
            }
            for (const auto &q : qs) if (q.t)
                for (const auto &t : f) if (many(t) && t.t)
                    add_ac(base,merge_at_root(q,t));
            for (const auto &z : base) {
                add_ac(inner,lift_B(z,0));
                for (const auto &u : right)
                    add_ac(inner,shift_v(merge_at_root(z,u),u.t));
            }
            // When S is a single edge H adds a triangle at q.
            for (const auto &q : qs) if (q.t) add_ac(inner,cycle(q,leaf()));
            for (const auto &p : ps) for (const auto &h : inner)
                add_ac(via,lift_B(merge_at_root(p,h),p.t));
            for (const auto &a : direct) for (const auto &b : via)
                add_ac(result,max_v(a,b,0));
        }
    }
    cout << "avoid " << result.size() << '\n';
    return result;
}

// h = 1. At q use a second cut, either at u or with the two square ports.
Family require_q(const Family &f) {
    const auto e = leaf(), d = paid(e);
    Family tail, branch, ordinary, special, inner, result;
    for (const auto &a : f) {
        if (many(a)) add_ac(branch,paid(a));
        auto y = merge_at_root(e,a);
        if (!y.t) add_ac(tail,many(a) ? lift_B(y,0) : y);
        // w lies on a cycle, and the first of its two neighbours can
        // be omitted in a maximum independent set of T-w.
        for (const auto &b : f) if (b.t) {
            auto x = shift_v(drop_full(a),a.t);
            auto z = two_orders(e,x,b);
            assert(z.t == 0);
            add_ac(tail,z);
        }
        for (const auto &b : f) if ((many(a) || many(b)) && (a.t || b.t))
            add_ac(tail,two_orders(e,a,b));
    }
    for (const auto &q : f) if (q.t) {
        for (const auto &t : f) if (!t.t) add_ac(ordinary,merge_at_root(q,t));
        for (const auto &t : tail) add_ac(special,merge_at_root(q,t));
    }
    for (const auto &a : ordinary) for (const auto &b : branch) {
        auto z = merge_at_root(a,b);
        z.t = 1;
        add_ac(inner,z);
    }
    for (const auto &a : special) {
        auto z = merge_at_root(a,d);
        z.t = 1;
        add_ac(inner,z);
    }
    const auto sq = square_ports();
    for (const auto &p : f) {
        for (const auto &h : inner) add_ac(result,lift_B(merge_at_root(p,h),0));
        for (const auto &q : f) if (q.t)
            add_ac(result,lift_B(merge_at_root(p,merge_at_root(q,sq)),0));
    }
    cout << "tail " << tail.size() << " ordinary " << ordinary.size()
         << " special " << special.size() << " inner " << inner.size()
         << " require " << result.size() << '\n';
    return result;
}

bool stems(const Family &f, const Family &a, const Family &b) {
    Family extra, old;
    auto add = [&](const Profile &p) {
        if (!covers(f,p)) add_ac(extra,p);
    };
    for (const auto &p : a) add(p);
    for (const auto &p : b) add(p);
    for (;;) {
        auto cur = extra;
        for (const auto &q : cur) if (!covers(old,q)) {
            if (!good(q)) return false;
            for (const auto &p : f) add(merge_at_root(p,q));
        }
        if (all_of(extra.begin(),extra.end(),[&](const auto &p) { return covers(cur,p); }))
            break;
        old = std::move(cur);
    }
    // Recheck the entire resulting certificate, without any freshness test.
    auto covered = [&](const Profile &p) { return covers(f,p) || covers(extra,p); };
    for (const auto &p : a) if (!covered(p)) return false;
    for (const auto &p : b) if (!covered(p)) return false;
    for (const auto &q : extra) {
        if (!good(q)) return false;
        for (const auto &p : f) if (!covered(merge_at_root(p,q))) return false;
    }
    cout << "extra " << extra.size() << " stem_pairs " << f.size()*extra.size() << '\n';
#ifdef CHECK_RANK_FOUR_ROWS
    rank_three::write(clog,f);
    rank_three::write(clog,extra);
#endif
    return true;
}
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    auto a = avoid_q(f);
    auto b = require_q(f);
    return stems(f,a,b) ? 0 : 1;
}
