// Three first operations on a rooted tree. The table contains only the
// original 38 single scores and six sums. No new synchronization rules.
#define CHECK_TREE_OPTIMAL
#include "../../lean/edge-loss/check_tree_cost.cpp"
#ifdef NDEBUG
#error Assertions are required
#endif

namespace {
using Set = vector<Profile>;
Profile point() {
    Profile p = leaf();
    p.singleton = p.t = 1;
    p.v[0] = p.v[6] = 1;
    p.v[2] = p.v[3] = -4;
    return p;
}

Profile combine(const Profile &x, const Profile &y) {
    Profile z;
    z.t = x.t * (1-y.t);
    int bonus = 5 * x.t * y.t;
    for (auto [k,i,j] : single_rules) {
        if (x.v[i] == missing || y.v[j] == missing) continue;
        z.v[k] = max(z.v[k], x.v[i]+y.v[j]+bonus);
    }
    for (auto [k,a,b,c,d] : double_rules) {
        int l = x.total(a,b), r = y.total(c,d);
        if (l == missing || r == missing) continue;
        int s = l+r+2*bonus;
        z.v[k] = max(z.v[k], k < S ? (s+(s>0))/2 : s);
    }
    for (int k = S; k < N; ++k) {
        auto [a,b] = slots[k-S];
        z.v[k] = max(z.v[k],z.total(a,b));
    }
    for (int i = 0; i < N; ++i) {
        int h = i < S ? 1 : 2;
        z.v[i] = z.v[i] < -20*h ? missing : min(15*h,z.v[i]);
    }
    return z;
}

Set close(const Set &start) {
    struct Candidate : Profile { int round; };
    vector<Candidate> v;
    for (auto &p : start) v.push_back({p,0});
    for (int k = 0; ; ++k) {
        auto next = v;
        bool changed = false;
        for (auto &p : v) for (auto &q : v) {
            if (q.singleton || (p.round != k && q.round != k)) continue;
            auto z = combine(p,q);
            if (any_of(next.begin(),next.end(),[&](auto &a){return weaker(a,z);}))
                continue;
            erase_if(next,[&](auto &a){return weaker(z,a);});
            next.push_back({z,k+1});
            changed = true;
        }
        if (!changed) return {v.begin(),v.end()};
        v.swap(next);
    }
}

void emit(const Set &v) {
    cout << v.size() << '\n';
    for (auto &p : v) {
        cout << p.t << ' ' << p.singleton;
        for (int x : p.v) cout << ' ' << x;
        cout << '\n';
    }
}
} // namespace

int main() {
    build_rules();
    for (auto [k,i,j] : single_rules) cout << "S " << k << ' ' << i << ' ' << j << '\n';
    for (auto [k,i,j,m,n] : double_rules)
        cout << "P " << k << ' ' << i << ' ' << j << ' ' << m << ' ' << n << '\n';
    cout << "tables\n";
    Set stars;
    for (Profile z = point(); !covers(stars,z); z = combine(z,point()))
        stars.push_back(z);
    emit(stars);
    emit(close(stars));
}
