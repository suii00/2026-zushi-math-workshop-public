// All connected labelled old graphs of order 2..6, all independent end
// configurations, all endpoint pairs, and ears with 1..16 internal vertices.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>

#ifdef NDEBUG
#error "Keep assertions enabled"
#endif

using Mask = unsigned;
using Graph = std::array<Mask, 24>;

constexpr Mask bit(int v) { return Mask{1} << v; }
int first(Mask s) { assert(s); return std::countr_zero(s); }

void link(Graph &g, int a, int b) {
    g[a] |= bit(b);
    g[b] |= bit(a);
}

bool independent(const Graph &g, Mask s) {
    for (Mask v = s; v; v &= v-1)
        if (g[first(v)] & s) return false;
    return true;
}

bool connected(const Graph &g, int n) {
    Mask visited = 0, todo = 1;
    while (todo) {
        int v = first(todo);
        visited |= bit(v);
        todo = (todo | g[v]) & ~visited;
    }
    return visited == bit(n)-1;
}

// Find an occupied start with a cheap opening, if possible.
struct Opening {
    int a, b, z, t, type;
};

Opening choose(const Graph &old, Mask pegs, int a, int b) {
    if (!(pegs & (bit(a) | bit(b)))) return {a,b,-1,-1,0};
    Opening fallback{};
    for (int i = 0; i < 2; ++i, std::swap(a,b)) {
        if (!(pegs & bit(a))) continue;
        for (Mask nn = old[a]; nn; nn &= nn-1) {
            int z = first(nn);
            Mask hit = old[z] & pegs & ~bit(a);
            if (!hit) return {a,b,z,-1,1};
            if (std::has_single_bit(hit)) return {a,b,z,first(hit),2};
            for (Mask h = hit; h; h &= h-1)
                if (old[first(h)] != bit(z)) return {a,b,z,first(h),3};
            fallback = {a,b,z,first(hit),4};
        }
    }
    assert(fallback.type == 4);
    return fallback;
}

std::array<std::uint64_t,5> types{};
std::array<int,17> peaks{};
std::uint64_t boards = 0, trials = 0, jumps = 0;

int run(const Graph &old, int n, Mask pegs, Opening plan, int r) {
    auto [a,b,z,t,type] = plan;
    Graph g = old;
    auto p = [&](int i) {
        assert(0 <= i && i <= r+1);
        return i == 0 ? a : i == r+1 ? b : n+i-1;
    };
    for (int i = 0; i <= r; ++i) link(g,p(i),p(i+1));
    Mask s = pegs | (bit(n+r)-bit(n));
    int cost = 0;
    auto jump = [&](int i, int j, int k) {
        assert(i != k && (g[i] & bit(j)) && (g[j] & bit(k)));
        assert((s & bit(i)) && (s & bit(j)) && !(s & bit(k)));
        s ^= bit(i) | bit(j) | bit(k);
        ++cost;
    };
    if (type == 0) {
        for (int i = 2; i <= r; i += 2) jump(p(i),p(i-1),p(i-2));
        if (r >= 2 && (old[a] & s)) {
            jump(first(old[a] & s),a,p(1));
            if (r >= 4) jump(p(1),p(2),p(3));
            if (r >= 6) jump(p(4),p(3),p(2));
        }
    } else {
        jump(p(1),a,z);
        if (type == 2 || type == 4 || (type == 3 && r <= 2)) jump(t,z,a);
        if (type == 3 && r >= 3) {
            int w = first(old[t] & ~bit(z));
            jump(z,t,w);
            if (old[w] & s) jump(first(old[w] & s),w,t);
        }
        for (int i = 3; i <= r; i += 2) jump(p(i),p(i-1),p(i-2));
        if (r >= 3 && (s & bit(a))) {
            if (type == 2) jump(p(1),a,z);
            else {
                assert(type == 4);
                jump(a,p(1),p(2));
                if (r >= 5) jump(p(3),p(2),p(1));
            }
        }
        if (r >= 2 && (s & bit(b)) && (s & bit(p(r)))) {
            jump(b,p(r),p(r-1));
            if (s & bit(p(r-2))) jump(p(r-2),p(r-1),p(r));
        }
    }
    assert(independent(g,s));
    assert(std::popcount(s) + cost == r + std::popcount(pegs));
    ++trials;
    ++types[type];
    jumps += cost;
    return cost;
}

void audit(const Graph &g, int n) {
    ++boards;
    std::array<Mask,64> sets{};
    int count = 0, alpha = 0;
    for (Mask s = 0; s < bit(n); ++s)
        if (independent(g,s)) {
            sets[count++] = s;
            alpha = std::max(alpha,std::popcount(s));
        }
    for (int a = 0; a < n; ++a)
        for (int b = a+1; b < n; ++b) {
            std::array<int,17> gain{};
            for (int i = 0; i < count; ++i) {
                Mask s = sets[i];
                // For fixed old pegs, scan the new path left to right.
                int absent = 0, present = -100;
                for (int r = 1; r <= 16; ++r) {
                    int next = absent + 1;
                    if (r == 1 && (s & bit(a))) next = -100;
                    absent = std::max(absent,present);
                    present = next;
                    int extra = (s & bit(b)) ? absent : std::max(absent,present);
                    gain[r] = std::max(gain[r],std::popcount(s)+extra-alpha);
                }
            }
            for (int i = 0; i < count; ++i) {
                auto plan = choose(g,sets[i],a,b);
                for (int r = 1; r <= 16; ++r) {
                    int delta = run(g,n,sets[i],plan,r) + gain[r] - r;
                    assert(delta <= 3);
                    peaks[r] = std::max(peaks[r],delta);
                }
            }
        }
}

int main() {
    for (int n = 2; n <= 6; ++n)
        for (Mask mask = 0; mask < bit(n*(n-1)/2); ++mask) {
            Graph g{};
            int k = 0;
            for (int i = 0; i < n; ++i)
                for (int j = i+1; j < n; ++j)
                    if (mask & bit(k++)) link(g,i,j);
            if (connected(g,n)) audit(g,n);
        }
    assert(boards == 27475);
    std::cout << "boards " << boards << " trials " << trials << " jumps " << jumps << "\n";
    std::cout << "openings";
    for (auto v : types) std::cout << " " << v;
    std::cout << "\npeaks";
    for (int r = 1; r <= 16; ++r) std::cout << " " << peaks[r];
    std::cout << "\n";
}
