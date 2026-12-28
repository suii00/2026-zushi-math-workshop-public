// Candidate inequalities for FreeTrees.md. audit_free.cpp verifies the closure.
#define CHECK_TREE_OPTIMAL
#include "../../lean/edge-loss/check_tree_cost.cpp"

namespace {
using Family = vector<Profile>;
constexpr int low = -124, high = 93;

void trim(Profile &p) {
    for (int k = S; k < N; ++k) {
        auto [a,b] = slots[k-S];
        p.v[k] = max(p.v[k], p.total(a,b));
    }
    for (int k = 0; k < N; ++k) {
        int h = k < S ? 1 : 2;
        p.v[k] = p.v[k] < h*low ? missing : min(h*high,p.v[k]);
    }
}

struct Weight {
    int unit; // 6n or 10 alpha
    Profile point() const {
        if (unit == 6) return leaf();
        Profile p;
        p.t = 1;
        p.singleton = true;
        p.v[index_of("")] = p.v[index_of("DC")] = unit;
        p.v[index_of("D")] = p.v[index_of("D_")] = unit-31;
        trim(p);
        return p;
    }
    Profile combine(const Profile &x, const Profile &y) const {
        Profile z;
        z.t = x.t*(1-y.t);
        int bonus = (unit == 6 ? 31 : 21)*x.t*y.t;
        for (auto [k,i,j] : single_rules) {
            if (x.v[i] != missing && y.v[j] != missing)
                z.v[k] = max(z.v[k], x.v[i]+y.v[j]+bonus);
        }
        for (auto [k,a,b,c,d] : double_rules) {
            int l = x.total(a,b), r = y.total(c,d);
            if (l == missing || r == missing) continue;
            int s = l+r+2*bonus;
            z.v[k] = max(z.v[k], k < S ? (s+(s>0))/2 : s);
        }
        trim(z);
        return z;
    }
    Family stars() const {
        Family a;
        const auto e = point();
        for (auto p = e; !covers(a,p); p = combine(p,e)) a.push_back(p);
        return a;
    }
    // For the first family the right input comes from that same family.
    // Subsequently it comes only from the preceding round's possible sides.
    Family close(const Family &a, const Family &right, bool first) const {
        struct Candidate : Profile { int born; };
        vector<Candidate> v;
        for (auto &p : a) v.push_back({p,0});
        for (int r = 0; ; ++r) {
            auto next = v;
            bool changed = false;
            auto add = [&](const Profile &p, const Profile &q) {
                if (q.singleton) return;
                auto z = combine(p,q);
                if (any_of(next.begin(),next.end(),[&](auto &u){return weaker(u,z);}))
                    return;
                erase_if(next,[&](auto &u){return weaker(z,u);});
                next.push_back({z,r+1});
                changed = true;
            };
            for (auto &p : v) {
                if (first) {
                    for (auto &q : v) if (p.born == r || q.born == r) add(p,q);
                } else if (p.born == r) {
                    for (auto &q : right) add(p,q);
                }
            }
            if (!changed) return {v.begin(),v.end()};
            v.swap(next);
        }
    }
    bool poor(const Profile &p, const Profile &q) const {
        auto z = combine(p,q);
        return max(z.v[index_of("D")],z.v[index_of("U")]) < -3;
    }
    Family filter(const Family &v) const {
        Family a;
        for (auto &p : v) {
            for (auto &q : v) {
                if (p.singleton && q.singleton) continue;
                if (poor(p,q) && poor(q,p)) {
                    a.push_back(p);
                    break;
                }
            }
        }
        return a;
    }
    static void dump(const Family &v) {
        cout << v.size() << '\n';
        for (const auto &x : v) {
            cout << x.t << ' ' << x.singleton;
            for (int k : x.v) cout << ' ' << k;
            cout << '\n';
        }
    }
    void write() const {
        const auto a = stars();
        auto v = close(a,{},true);
        cout << unit << '\n';
        dump(a);
        for (int round = 0; round < 10; ++round) {
            dump(v);
            auto r = filter(v);
            if (r.empty()) return;
            v = close(a,r,false);
        }
        throw logic_error("no empty round");
    }
};
}

int main() {
    build_rules();
    for (auto [k,i,j] : single_rules) cout << "S " << k << ' ' << i << ' ' << j << '\n';
    for (auto [k,i,j,m,n] : double_rules)
        cout << "P " << k << ' ' << i << ' ' << j << ' ' << m << ' ' << n << '\n';
    cout << "tables\n";
    for (int u : {6,10}) Weight{u}.write();
}
