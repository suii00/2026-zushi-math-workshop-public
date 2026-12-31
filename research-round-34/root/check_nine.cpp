// Nine vertices, five contacts. See Nine.md for the cases outside this search.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#ifdef NDEBUG
#error "Assertions required"
#endif

namespace {
using namespace std;
constexpr int C = 31, full = 511;
int g[512], memo[512];
long long bases, parts, graphs, selected, exceptions;
int low(int s) { return s & -s; }

int component(int m, int p) {
    int seen = p;
    while (p) {
        int v = low(p);
        p ^= v;
        int adj = m & g[v] & ~seen;
        seen |= adj;
        p |= adj;
    }
    return seen;
}
bool connected(int m) { return component(m, low(m)) == m; }

bool perfect(int m) {
    if (!m) return true;
    int v = low(m);
    for (int a = g[v] & m; a; a &= a - 1)
        if (perfect(m ^ v ^ low(a))) return true;
    return false;
}

// O alone, on all nine vertices. Each move removes one peg.
bool two(int m) {
    int& h = memo[m];
    if (h) return h > 0;
    bool independent = true;
    for (int t = m; t; t &= t - 1) {
        int v = low(t);
        for (int a = g[v] & m; a; a &= a - 1) {
            independent = false;
            for (int b = g[v] & ~m; b; b &= b - 1)
                if (two(m ^ v ^ low(a) ^ low(b))) {
                    h = 1;
                    return true;
                }
        }
    }
    h = independent && (m & (m - 1)) ? 1 : -1;
    return h > 0;
}

// 2: strong statement. 1: need the hole w. 0: no certificate.
int mark(int u, int p) {
    int result = 0;
    for (int t = u ^ p; t; t &= t - 1) {
        int v = low(t);
        int side = component(u ^ v, p);
        int rest = u ^ v ^ side;
        while (rest) {
            int h = component(rest, low(rest));
            if (!(g[v] & C & h)) break;
            rest ^= h;
        }
        if (rest) continue;
        int w = g[v] & side;
        assert(w);
        bool strong = true;
        for (int x = u ^ v; x; x = (x - 1) & (u ^ v)) {
            if (two(full ^ x)) continue;
            strong = false;
            // Each w in this set of holes would violate the implication.
            w &= ~x;
            if (!w) break;
        }
        if (strong) return 2;
        if (w) result = 1;
    }
    return result;
}

void test(int u) {
    ++graphs;
    for (int v = 1; v <= 256; v *= 2)
        if (popcount(unsigned(g[v])) < 2) return;
    for (int t = full ^ C; t; t = (t - 1) & (full ^ C))
        if (popcount(unsigned(t)) > popcount(unsigned(full ^ u))
            && connected(full ^ t)) return;
    for (int v = 1; v <= 256; v *= 2)
        if (!perfect(full ^ v)) return;
    ++selected;
    fill_n(memo, 512, 0);
    for (int p = 1; p <= 16; p *= 2) {
        int score = mark(u, p);
        assert(score);
        if (score == 1) ++exceptions;
    }
}

// Add the vertex i (a single bit) with every possible neighbourhood < i.
void extend(int i, int bound) {
    if (i == bound) {
        int u = bound - 1;
        for (int v = 32; v < bound; v *= 2)
            if (connected(u ^ v)) return;
        if (!connected(u)) return;
        ++parts;
    }
    if (i == 512) {
        test(bound - 1);
        return;
    }
    assert(!g[i]);
    for (int j = 0; j < i; ++j) {
        if (j) {
            int b = low(j);
            g[b] ^= i;
            g[i] ^= b;
        }
        assert(g[i] == (j ^ (j >> 1)));
        extend(i * 2, bound);
    }
    // The last Gray code is the high bit.
    g[i / 2] ^= i;
    g[i] ^= i / 2;
    assert(!g[i]);
}

bool least(int code) {
    array<int, 5> a{1, 2, 4, 8, 16};
    do {
        int r = 0, b = 1;
        for (int i = 0; i < 5; i++)
            for (int j = 0; j < i; j++, b *= 2)
                if (g[a[i]] & a[j]) r |= b;
        if (r < code) return false;
    } while (next_permutation(a.begin(), a.end()));
    return true;
}
} // namespace

int main() {
    using namespace std;
    for (int u : {256, 128}) {
        bases = parts = graphs = selected = exceptions = 0;
        for (int z = 0; z < 1024; z++) {
            fill_n(g, 512, 0);
            int b = 1;
            for (int v = 1; v <= 16; v *= 2)
                for (int w = 1; w < v; w *= 2, b *= 2)
                    if (z & b) {
                        g[v] |= w;
                        g[w] |= v;
                    }
            if (least(z)) {
                ++bases;
                extend(32, u);
            }
        }
        assert(bases == 34);
        cout << popcount(unsigned(u - 1)) << ' ' << bases << ' ' << parts
             << ' ' << graphs << ' ' << selected << ' ' << 5 * selected
             << ' ' << exceptions << endl;
    }
}
