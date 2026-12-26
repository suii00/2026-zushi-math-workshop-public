// See ClusterStars.md. We reuse only the 17-word profile calculus.
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"

namespace {
enum Kind { A, U, V, B, H, R, kinds };
using Tables = array<Family,kinds>;
struct Join { Kind left, right, out; };
constexpr Join joins[] = {
    {A,A,A}, {A,V,A},        // marked clique entered at a nonrepresentative
    {U,A,U},                 // leaf of an ordinary star
    {V,A,V}, {V,U,V},        // center of an ordinary star
    {B,A,B}, {B,V,B}         // a single mark before the clique is assembled
};

Profile marked_pair() { return drop_full(merge_at_root(leaf(),leaf())); }

// The marked vertex contributes nothing to the nominal independent set.
// Its terminal vacancy is required independently of the nominal count.
Profile hide_mark(const Profile &b) {
    auto p = drop_full(shift_v(b,b.t));
    p.t = 0;
    return p;
}

// Four assembly orders with root a. At most one of a,b,c has t=1.
Profile triangle(const Profile &a, const Profile &b, const Profile &c) {
    auto m = merge_at_root;
    auto x = max_v(m(m(a,b),c),m(m(a,c),b),a.t);
    auto y = max_v(m(a,m(b,c)),m(a,m(c,b)),a.t);
    return max_v(x,y,a.t);
}

// Generate candidates only. Shortcuts below are not used for verification.
Tables generate() {
    Tables old,t;
    for (Kind i : {U,V,B,R}) t[i].push_back(leaf());
    t[A].push_back(marked_pair());
    while (true) {
        auto next = t;
        bool changed = false;
        auto admit = [&](Kind k, const Profile &p) {
            if (covers(next[k],p)) return;
            add_ac(next[k],p);
            changed = true;
        };
        for (auto [i,j,k] : joins) for (const auto &p : t[i]) {
            bool fresh = !covers(old[i],p);
            for (const auto &q : t[j])
                if (fresh || !covers(old[j],q)) admit(k,merge_at_root(p,q));
        }
        for (const auto &b : t[B]) admit(H,hide_mark(b));
        const auto &h = t[H];
        vector<bool> fresh;
        for (const auto &p : h) {
            fresh.push_back(!covers(old[H],p));
            admit(R,merge_at_root(leaf(),p));
        }
        for (size_t i = 0; i < h.size(); ++i) for (size_t j = 0; j < h.size(); ++j)
            if (fresh[i] || fresh[j]) admit(A,triangle(h[i],h[j],leaf()));
        for (Kind k : {A,R}) for (const auto &p : t[k]) {
            bool new_parent = !covers(old[k],p);
            Family left;
            for (const auto &q : h) left.push_back(merge_at_root(p,q));
            for (size_t i = 0; i < h.size(); ++i) for (size_t j = 0; j <= i; ++j) {
                if (!new_parent && !fresh[i] && !fresh[j]) continue;
                auto z = merge_at_root(left[i],h[j]);
                if (covers(next[k],z)) continue;
                z = max_v(z,merge_at_root(left[j],h[i]),p.t);
                if (!covers(next[k],z)) admit(k,triangle(p,h[i],h[j]));
            }
        }
        if (!changed) return t;
        old = std::move(t);
        t = std::move(next);
    }
}

int margin(const Profile &p) {
    int ans = missing;
    for (int i = 0; i < W; ++i) {
        if (p.v[2*i] != missing) ans = max(ans,p.v[2*i] - fee[i]);
    }
    for (int k = S; k < N; ++k) if (p.v[k] != missing) {
        auto [i,j] = slots[k-S];
        int total = p.v[k] - fee[i/2] - fee[j/2];
        ans = max(ans,(total + (total > 0))/2); // ceil(total / 2)
    }
    return ans;
}

bool certify(const Tables &t) {
    if (!covers(t[A],marked_pair())) return false;
    for (Kind k : {U,V,B,R}) if (!covers(t[k],leaf())) return false;
    size_t edges = 0, triples = 0;
    for (auto [i,j,k] : joins) for (const auto &p : t[i]) for (const auto &q : t[j]) {
        ++edges;
        if (!covers(t[k],merge_at_root(p,q))) return false;
    }
    for (const auto &b : t[B]) if (!covers(t[H],hide_mark(b))) return false;
    for (const auto &p : t[H]) {
        if (p.t != 0 || !covers(t[R],merge_at_root(leaf(),p))) return false;
        for (const auto &q : t[H]) {
            if (!covers(t[A],triangle(p,q,leaf()))) return false;
            ++triples;
        }
    }
    // The last two arguments of triangle are symmetric.
    for (Kind k : {A,R}) for (const auto &p : t[k]) {
        if (p.t != (k == R)) return false;
        for (size_t i = 0; i < t[H].size(); ++i) for (size_t j = 0; j <= i; ++j) {
            ++triples;
            if (!covers(t[k],triangle(p,t[H][i],t[H][j]))) return false;
        }
    }
    int marked = 100, center = 100, rep = 100, other = 100;
    for (const auto &p : t[A]) marked = min(marked,margin(p));
    for (const auto &p : t[V]) center = min(center,margin(p));
    for (const auto &p : t[R]) rep = min(rep,margin(p));
    for (const auto &p : t[U]) for (const auto &q : t[V])
        other = min(other,margin(merge_at_root(p,q)));
    cout << "tables A U V B H R";
    for (const auto &s : t) cout << ' ' << s.size();
    cout << "\nbridges " << edges << " triangles " << triples
         << " reverse " << t[U].size()*t[V].size()
         << "\nmargin marked center rep other " << marked << ' ' << center
         << ' ' << rep << ' ' << other << '\n';
    return marked >= 2 && center >= 1 && rep >= 0 && other >= 0;
}
} // namespace

int main() {
    build_rules();
    return certify(generate()) ? 0 : 1;
}
