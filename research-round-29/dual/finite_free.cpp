// FreeTrees.md. Ordinary jumps only, with one starting hole.
// Input: n, independence number, and edges in pairs of letters a,...,r.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif

namespace {
using namespace std;
struct Board {
    int n;
    unsigned full;
    array<unsigned,18> adj{};
    vector<signed char> memo;
    Board(int order, const string &edges)
        : n(order), full((1u<<n)-1), memo(1u<<n,-1) {
        assert(edges.size() == 2u*(n-1));
        for (size_t i = 0; i < edges.size(); i += 2) {
            int x = edges[i]-'a', y = edges[i+1]-'a';
            assert(0 <= x && x < n && 0 <= y && y < n && x != y);
            assert(!(adj[x] >> y & 1u));
            adj[x] |= 1u<<y;
            adj[y] |= 1u<<x;
        }
        unsigned seen = 1;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (seen >> j & 1u) seen |= adj[j];
        assert(seen == full);
    }
    int alpha(unsigned bits) const {
        if (bits == 0) return 0;
        int i = countr_zero(bits);
        return max(alpha(bits & (bits-1)), 1+alpha((bits & (bits-1)) & ~adj[i]));
    }
    int finish(unsigned s) {
        if (memo[s] >= 0) return memo[s];
        int best = 0;
        bool conflict = false;
        for (unsigned t = s; t; t &= t-1) {
            unsigned nbr = adj[countr_zero(t)];
            unsigned from = nbr & s, to = nbr & ~s;
            if (from) conflict = true;
            for (unsigned i = from; i; i &= i-1)
                for (unsigned k = to; k; k &= k-1)
                    best = max(best,finish(s^(i&-i)^(t&-t)^(k&-k)));
        }
        assert((best > 0) == conflict);
        return memo[s] = best ? best : popcount(s);
    }
};
} // namespace

int main() {
    int n, a, tested = 0;
    string edges;
    while (cin >> n >> a >> edges) {
        assert(2 <= n && n <= 18);
        Board g(n,edges);
        assert(g.alpha(g.full) == a);
        int f = 0;
        for (int i = 0; i < n; ++i) f = max(f,g.finish(g.full^(1u<<i)));
        int d = a-f;
        assert(31*d <= min(6*n,10*a)+3);
        if (5*d == n || 3*d == a)
            cout << n << ' ' << a << ' ' << f << ' ' << edges << '\n';
        ++tested;
    }
    cout << "tested " << tested << '\n';
}
