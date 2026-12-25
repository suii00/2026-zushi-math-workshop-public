// Independent legal-move calculation for Occupied.md, C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
constexpr int maxn = 12;
using Mask = unsigned;
int n;
Mask all;
std::array<Mask,maxn> adj;
std::array<int, 1 << maxn> f, indep;
Mask bit(Mask a) { return a & -a; }
int idx(Mask a) { return std::countr_zero(a); }
Mask neighbours(Mask a) {
    Mask z = 0;
    for (; a; a -= bit(a)) z |= adj[idx(a)];
    return z;
}
Mask component(Mask p) {
    Mask t = bit(p);
    while (true) {
        auto u = t | (p & neighbours(t));
        if (u == t) return t;
        t = u;
    }
}
bool bip(Mask p) {
    while (p) {
        Mask c[2] = {bit(p), 0}, frontier = c[0];
        int k = 0;
        while (frontier) {
            Mask q = neighbours(frontier) & p;
            if (q & c[k]) return false;
            k ^= 1;
            frontier = q & ~c[k];
            c[k] |= q;
        }
        p &= ~(c[0] | c[1]);
    }
    return true;
}
int alpha(Mask p) {
    if (!p) return 0;
    int& out = indep[p];
    if (out) return out;
    Mask q = p ^ bit(p);
    return out = std::max(alpha(q), 1 + alpha(q & ~adj[idx(p)]));
}
int solve(Mask p) {
    int& out = f[p];
    if (out) return out;
    for (Mask t=p; t; t-=bit(t)) {
        Mask b = bit(t), q = adj[idx(t)];
        for (Mask u=q&p; u; u-=bit(u))
            for (Mask v=q&~p; v; v-=bit(v))
                out = std::max(out, solve(p ^ b ^ bit(u) ^ bit(v)));
    }
    if (!out) out = std::popcount(p);
    return out;
}
using Contacts = std::array<Mask,maxn>;
int matching(Contacts& v, int size) {
    if (size <= 1) return 0;
    int out = matching(v, size-1);
    for (int i=0; i < size-1; ++i) {
        if (!(v[i] & v[size-1])) continue;
        std::swap(v[i], v[size-2]);
        out = std::max(out, 1 + matching(v, size-2));
        std::swap(v[i], v[size-2]);
    }
    return out;
}
struct Stats {
    std::uint64_t graphs=0, cases=0, shared=0, tight=0, third=0, thirdtight=0;
};
void check(Mask p, Stats& st) {
    Contacts v{};
    int t = 0;
    for (Mask left=p; left;) {
        auto u = component(left);
        if (u != bit(u)) v[t++] = neighbours(u) & ~p;
        left ^= u;
    }
    int b = matching(v, t), a = alpha(p), g = solve(p);
    if (4*g < a+b) throw std::logic_error("inequality failed");
    ++st.cases;
    st.shared += (b>0);
    st.tight += (4*g==a+b);
    if (3*g<a && !(st.third++)) {
        std::cout << "third fails: " << p << ' ' << a << ' ' << g;
        for (int i=0; i<n; ++i) std::cout << ' ' << adj[i];
        std::cout << '\n';
    }
    st.thirdtight += (3*g==a);
}
void enumerate(int i, int j, Stats& st) {
    if (j==n) {
        if (component(all) != all) return;
        ++st.graphs;
        std::fill_n(f.begin(), all+1, 0);
        std::fill_n(indep.begin(), all+1, 0);
        for (Mask p=1; p!=all; p=2*p+1) {
            if (!bip(p)) break;
            check(p, st);
        }
        return;
    }
    int a = (i+1==j ? 0 : i+1), b = j + (i+1==j);
    enumerate(a,b,st);
    adj[i] |= 1u << j; adj[j] |= 1u << i;
    enumerate(a,b,st);
    adj[i] ^= 1u << j; adj[j] ^= 1u << i;
}
}
int main() {
    for (n=2;n<=7;++n) {
        all = (1u << n)-1;
        Stats st;
        enumerate(0,1,st);
        std::cout << n << ' ' << st.graphs << ' ' << st.cases << ' ' << st.shared
                  << ' ' << st.tight << ' ' << st.third << ' ' << st.thirdtight << std::endl;
    }
}
