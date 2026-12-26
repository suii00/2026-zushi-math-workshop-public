// The theta case, with arbitrary trees attached to the core.
// The proof reuses the kernel and certified unicyclic profiles.
#ifndef CHECK_PARALLEL
#include <stdexcept>
#define main unicyclic_main
#include "check_unicyclic_all.cpp"
#undef main

namespace {
using Family = vector<Profile>;

void require(bool b) {
    if (!b) throw runtime_error("theta certificate failed");
}

#else
namespace {
#endif

Profile two(const Profile &p, const Profile &q, const Profile &r) {
    auto z = merge_at_root(merge_at_root(p,q),r);
    return max_v(z, merge_at_root(merge_at_root(p,r),q), z.t);
}

Profile loss_two(Profile z) {
    for (int i = 0; i < N; ++i)
        if (z.v[i] != missing) z.v[i] -= i < S ? 10 : 20;
    z.normalize();
    return z;
}

// Find candidate profiles by trying to extend each one along arbitrary
// stems. A failed trial makes no claim about the graph. Every successful
// trial must be covered by the final family whose closure we verify.
struct Certificate {
    const Family &trees;
    Family initial, covered, rejected, trial, path, used;
    explicit Certificate(const Family &t, const Family &u) : trees(t), initial(u) {
        for (auto &p : t) add_antichain(initial,p);
    }
    bool explore(const Profile &z) {
        if (!z.good0_single()) return false;
        for (auto &a : rejected) if (weaker(z,a)) return false;
        if (covers(trial,z) || covers(path,z) ||
            covers(initial,z) || covers(covered,z)) return true;
        path.push_back(z);
        for (auto &a : trees)
            if (!explore(merge_at_root(a,z))) {
                path.pop_back();
                erase_if(rejected,[&](auto &b){return weaker(b,z);});
                rejected.push_back(z);
                return false;
            }
        path.pop_back();
        add_antichain(trial,z);
        return true;
    }
    bool accept(const Profile &z) {
        trial.clear();
        if (!explore(z)) return false;
        for (auto &a : trial) add_antichain(covered,a);
        used.push_back(z);
        return true;
    }
    void remove_accepted(Family &f) {
        erase_if(f,[&](const Profile &a){return accept(a);});
    }
    void verify() {
        auto check = [&](const Profile &a) {
            require(covers(initial,a) || covers(covered,a));
        };
        for (auto &a : used) check(a);
        for (auto &a : covered) {
            require(a.good0_single());
            for (auto &t : trees) check(merge_at_root(t,a));
        }
        cout << "theta uses=" << used.size()
             << " additional=" << covered.size()
             << " stem_pairs=" << covered.size() * trees.size() << '\n';
    }
};

struct Theta {
    const Family &trees, &uni;
    const Profile &one;
    Family rest, empty;
    Certificate cert;
    size_t refined = 0, rescued = 0;
    Theta(const Family &t, const Family &u)
        : trees(t), uni(u), one(t[0]), rest(t.begin()+1,t.end()), cert(t,u) {
        for (auto &a : t) add_antichain(empty,drop_full(a));
    }
    // P nontrivial. Try B alone. On the residual pairs try A, preserving
    // the exact independent number data from that instance of B.
    void decorated_p() {
        Family tails = uni;
        for (auto &z : rest) add_antichain(tails,z);
        Family mix;
        for (auto &q : trees)
            add_antichain(mix,max_v(drop_full(q),loss_two(q),q.t));
        for (auto &p : rest) {
            Family b[2][2];
            for (auto &w : uni) {
                auto z = merge_at_root(p,w);
                for (int d = 0; d <= z.t; ++d)
                    add_antichain(b[w.t][d],lift_B(z,d));
            }
            for (auto &x : b) for (auto &y : x) cert.remove_accepted(y);
            for (int r = 0; r <= p.t; ++r) for (int h : {0,1}) {
                auto &y = b[h][(p.t-r)*(1-h)];
                if (y.empty()) continue;
                ++rescued;
                Family a;
                for (auto &q : mix) if (h <= q.t) {
                    for (auto &w : tails) if (p.t*(1-w.t) == r) {
                        auto e = shift_v(two(p,q,w),q.t*(1-r)*(1-h));
                        e.t = r*(1-h);
                        add_antichain(a,e);
                    }
                }
                cert.remove_accepted(a);
                for (auto &z : a) for (auto &v : y)
                    require(cert.accept(max_v(z,v,r*(1-h))));
            }
        }
    }

    // Bare p, nontrivial Q (second=false), or bare p,q with t_G=0
    // and the next tree at s (second=true). Junctions leave a tree
    // with two contacts, other vertices leave a unicyclic component.
    void local(bool second, bool junction) {
        const auto &tails = junction ? rest : uni;
        vector<Family> assigned(empty.size());
        for (auto &q : trees) {
            if (!second && &q == &one) continue;
            auto d = drop_full(q);
            size_t k = 0;
            while (k < empty.size() && !weaker(empty[k],d)) ++k;
            require(k < empty.size());
            assigned[k].push_back(q);
        }
        for (size_t k = 0; k < empty.size(); ++k) {
            if (assigned[k].empty()) continue;
            auto &e = empty[k];
            auto d = second ? merge_at_root(one,e) : e;
            auto l = merge_at_root(one,d);
            Family first[2];
            for (auto &w : tails) {
                auto u = merge_at_root(one,w);
                auto x = max_v(merge_at_root(u,d),merge_at_root(l,w),0);
                add_antichain(first[u.t],x);
            }
            Family a[2][2];
            bool need = false;
            for (int h = 0; h <= e.t; ++h) for (int r : {0,1}) {
                int t = second ? 0 : r*(1-h);
                int delta = second ? e.t*r : e.t*(1-r)*(1-h);
                for (auto &v : first[r]) {
                    auto z = shift_v(v,delta);
                    z.t = t;
                    if (!cert.accept(z)) a[h][r].push_back(z);
                }
                if (!a[h][r].empty()) need = true;
            }
            if (!need) continue;
            for (auto &q : assigned[k]) {
                ++refined;
                Family b[2][2];
                for (auto &w : tails) {
                    auto z = merge_at_root(q,w);
                    for (int h = junction ? 0 : z.t; h <= z.t; ++h) {
                        auto hq = junction ? lift_B(z,z.t-h) : z;
                        if (second) hq = merge_at_root(one,hq);
                        auto u = merge_at_root(one,hq);
                        for (int r : {0,1}) if (!a[h][r].empty()) {
                            int t = second ? 0 : r*(1-h);
                            require(u.t >= t);
                            add_antichain(b[h][r],lift_B(u,u.t-t));
                        }
                    }
                }
                for (int h = 0; h <= q.t; ++h) for (int r : {0,1}) {
                    cert.remove_accepted(b[h][r]);
                    for (auto &x : a[h][r]) for (auto &y : b[h][r]) {
                        require(x.t == y.t);
                        require(cert.accept(max_v(x,y,x.t)));
                    }
                }
            }
        }
    }

    // p and q bare. The unrestrained version of A repairs all conflicts
    // at q by jumping into the rest, so a root-empty slot stays empty.
    void mandatory() {
        auto e = drop_full(one);
        Family a;
        for (auto &w : cert.initial) if (!w.t) {
            auto x = two(one,e,w);
            auto y = loss_two(two(one,one,w));
            add_antichain(a,max_v(x,y,1));
        }
        for (auto &v : a) require(cert.accept(v));
    }

    // Both neighbours are bare junctions and t_G=0.
    void junctions() {
        auto e = drop_full(one);
        Family a;
        for (auto &u : trees) {
            auto r = merge_at_root(one,u);
            auto x = two(one,r,e);
            auto y = shift_v(merge_at_root(one,two(one,e,u)),1);
            add_antichain(a,max_v(x,y,0));
        }
        for (auto &u : trees) for (auto &v : trees) {
            if (&u == &one && &v == &one) continue;
            auto r = two(one,u,v);
            auto x = two(one,r,e);
            x.t = 0;
            add_antichain(a,x);
        }
        for (auto &v : a) require(cert.accept(v));
    }

    void verify() {
        decorated_p();
        mandatory();
        junctions();
        for (bool second : {false,true}) for (bool junction : {true,false}) {
            local(second,junction);
        }
        cout << "theta fallback=" << rescued << " refined=" << refined << '\n';
        cert.verify();
    }
};
} // namespace
#ifndef CHECK_PARALLEL
int main() {
    Family u;
    require(verify_unicyclic_all(&u) == 0 && u.size() == 3912);
    auto trees = find_tree_family();
    Theta(trees,u).verify();
}
#endif
