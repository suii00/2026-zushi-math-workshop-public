#include "fs_solver.hpp"
#include <iostream>
#include <random>
#include <vector>
#include <numeric>

bool is_2connected(const Graph& g) {
    int n = g.n;
    if (n < 3) return false;
    for (int i = 0; i < n; ++i) if (std::popcount(g.adj[i]) < 2) return false;
    int tin[32], low[32], timer = 0;
    std::fill(tin, tin + n, -1);
    bool cut = false;
    auto dfs = [&](auto&& self, int u, int p) -> void {
        tin[u] = low[u] = timer++;
        int ch = 0;
        uint64_t m = g.adj[u];
        while (m) {
            int v = std::countr_zero(m); m &= m - 1;
            if (v == p) continue;
            if (tin[v] != -1) low[u] = std::min(low[u], tin[v]);
            else {
                ch++;
                self(self, v, u);
                if (cut) return;
                low[u] = std::min(low[u], low[v]);
                if (p != -1 && low[v] >= tin[u]) { cut = true; return; }
            }
        }
        if (p == -1 && ch > 1) cut = true;
    };
    dfs(dfs, 0, -1);
    if (cut) return false;
    for (int i = 0; i < n; ++i) if (tin[i] == -1) return false;
    return true;
}

// Forward greedy algorithm from V \ {h} trying to clear H while keeping >= ceil(|I|/2) pegs in I.
// Let's try a deterministic rule + 1-step lookahead or Warnsdorff!
int greedy_forward(const Graph& g, uint64_t I_mask, int h, int trials = 1) {
    int n = g.n;
    uint64_t full = (n == 64) ? ~uint64_t{0} : ((uint64_t{1} << n) - 1);
    uint64_t H_mask = full ^ I_mask;
    int best_I = 0;
    std::mt19937 rng(42);

    for (int t = 0; t < trials; ++t) {
        uint64_t s = full ^ (uint64_t{1} << h);
        int steps = 0;
        while ((s & H_mask) != 0 && steps++ < 4 * n) {
            // Collect all legal moves x - y -> z
            struct Move { int x, y, z, prio, score; };
            std::vector<Move> moves;
            uint64_t holes = full ^ s;
            uint64_t pegs = s;
            while (pegs) {
                int y = std::countr_zero(pegs); pegs &= pegs - 1;
                uint64_t xm = g.adj[y] & s;
                uint64_t zm = g.adj[y] & holes;
                while (xm) {
                    int x = std::countr_zero(xm); xm &= xm - 1;
                    uint64_t zm2 = zm;
                    while (zm2) {
                        int z = std::countr_zero(zm2); zm2 &= zm2 - 1;
                        bool xi = (I_mask >> x) & 1;
                        bool yi = (I_mask >> y) & 1;
                        bool zi = (I_mask >> z) & 1;
                        int prio = 0;
                        if (!xi && !yi && zi) prio = 4;      // HH -> I (+1 in I, -2 in H)
                        else if (xi && !yi && zi) prio = 3;  // I - H -> I (0 in I, -1 in H)
                        else if (!xi && !yi && !zi) prio = 2; // H - H -> H (0 in I, -1 in H)
                        else if (!xi && yi && !zi) prio = 1; // H - I -> H (-1 in I, 0 in H)
                        else continue;
                        // Score tie-breaker: prefer freeing/using vertices with fewer remaining H-neighbors
                        int sc = 0;
                        if (prio == 3) {
                            // Warnsdorff: count remaining full H-neighbors of x (prefer small, so we don't strand low-deg y's!)
                            // Actually prefer clearing y with SMALLEST number of full I-neighbors, and moving hole to x with SMALLEST number of full H-neighbors!
                            int deg_y_I = std::popcount(g.adj[y] & s & I_mask);
                            int deg_x_H = std::popcount(g.adj[x] & s & H_mask);
                            sc = -100 * deg_y_I - 10 * deg_x_H;
                            if (deg_x_H == 1) sc += 50; // careful not to isolate?
                        }
                        moves.push_back({x, y, z, prio, sc});
                    }
                }
            }
            if (moves.empty()) break;
            int max_p = 0;
            for (auto& mv : moves) max_p = std::max(max_p, mv.prio);
            std::vector<Move> top;
            for (auto& mv : moves) if (mv.prio == max_p) top.push_back(mv);
            Move chosen = top[0];
            if (t == 0) {
                for (auto& mv : top) if (mv.score > chosen.score) chosen = mv;
            } else {
                chosen = top[rng() % top.size()];
            }
            s ^= (uint64_t{1} << chosen.x) ^ (uint64_t{1} << chosen.y) ^ (uint64_t{1} << chosen.z);
        }
        if ((s & H_mask) == 0) {
            best_I = std::max<int>(best_I, std::popcount(s & I_mask));
        }
    }
    return best_I;
}

int main() {
    std::mt19937 rng(12345);
    // 1. Test 2-conn bipartite graphs n=6..16
    int bip_tot = 0, bip_det_fail = 0, bip_rand_fail = 0;
    for (int trial = 0; trial < 3000; ++trial) {
        int n = 6 + (trial % 11); // 6..16
        int h_sz = 2 + (rng() % (n / 2 - 1));
        int i_sz = n - h_sz;
        Graph g(n);
        for (int i=0;i<h_sz;++i) {
            g.add_edge(i, h_sz + (i%i_sz));
            g.add_edge(i, h_sz + ((i+1)%i_sz));
        }
        for (int j=0;j<i_sz;++j) {
            if (std::popcount(g.adj[h_sz+j])<2) {
                int u1=rng()%h_sz, u2=(u1+1+rng()%(h_sz-1))%h_sz;
                g.add_edge(u1, h_sz+j); g.add_edge(u2, h_sz+j);
            }
        }
        int extra = rng() % n;
        for (int e=0; e<extra; ++e) g.add_edge(rng()%h_sz, h_sz+(rng()%i_sz));
        if (!is_2connected(g) || exact_alpha(g) != i_sz) continue;
        bip_tot++;
        uint64_t I_mask = ((uint64_t{1} << i_sz) - 1) << h_sz;
        int target = (i_sz + 1) / 2;
        bool df = false, rf = false;
        for (int h = h_sz; h < n; ++h) {
            if (greedy_forward(g, I_mask, h, 1) < target) df = true;
            if (greedy_forward(g, I_mask, h, 20) < target) rf = true;
        }
        if (df) bip_det_fail++;
        if (rf) bip_rand_fail++;
    }
    std::cout << "Bip 2-conn n=6..16: tot=" << bip_tot << " det_fail=" << bip_det_fail << " rand20_fail=" << bip_rand_fail << "\n";

    // 2. Test 4-pocket K33-e (n=26) and Theta(L=3, k=10) (n=22)!
    {
        int n = 26; Graph g(n);
        for (int p=0;p<4;++p) {
            int h0=3*p, i0=12+3*p;
            for (int a=0;a<3;++a) for (int b=0;b<3;++b) if (!(a==0 && b==0)) g.add_edge(h0+a, i0+b);
            g.add_edge(h0, 25); g.add_edge(24, i0);
        }
        uint64_t I_mask = (((uint64_t{1} << 12) - 1) << 12) | (uint64_t{1} << 25);
        int w_det = 99, w_r = 99;
        for (int h=0;h<n;++h) if ((I_mask>>h)&1) {
            w_det = std::min(w_det, greedy_forward(g, I_mask, h, 1));
            w_r = std::min(w_r, greedy_forward(g, I_mask, h, 50));
        }
        std::cout << "4-pocket K33-e (n=26, |I|=13): det_worst=" << w_det << " rand50_worst=" << w_r << "\n";
    }
    {
        int k = 10, n = 2 + 2*k; Graph g(n);
        uint64_t I_mask = (uint64_t{1} << 1);
        for (int i=0;i<k;++i) {
            int x=2+2*i, y=3+2*i;
            g.add_edge(0,x); g.add_edge(x,y); g.add_edge(y,1);
            I_mask |= (uint64_t{1} << x);
        }
        int w_det = 99, w_r = 99;
        for (int h=0;h<n;++h) if ((I_mask>>h)&1) {
            w_det = std::min(w_det, greedy_forward(g, I_mask, h, 1));
            w_r = std::min(w_r, greedy_forward(g, I_mask, h, 50));
        }
        std::cout << "Theta(L=3, k=10) (n=22, |I|=11): det_worst=" << w_det << " rand50_worst=" << w_r << "\n";
    }

    // 3. Test 2-conn delta>=3 (n=8..14)
    int d3_tot = 0, d3_df = 0, d3_rf = 0;
    for (int trial = 0; trial < 1000; ++trial) {
        int n = 8 + (trial % 7);
        Graph g(n);
        for (int i=0;i<n;++i) g.add_edge(i, (i+1)%n);
        for (int i=0;i<n;++i) {
            int guard=0;
            while (std::popcount(g.adj[i])<3 && ++guard<30) {
                int v=rng()%n; if (v!=i) g.add_edge(i,v);
            }
        }
        bool ok3=true; for (int i=0;i<n;++i) if (std::popcount(g.adj[i])<3) ok3=false;
        if (!ok3 || !is_2connected(g)) continue;
        d3_tot++;
        // Pick 3 random maximal ISs
        for (int it=0; it<3; ++it) {
            std::vector<int> perm(n); std::iota(perm.begin(), perm.end(), 0);
            std::shuffle(perm.begin(), perm.end(), rng);
            uint64_t I_mask = 0;
            for (int u : perm) if ((g.adj[u] & I_mask) == 0) I_mask |= (uint64_t{1} << u);
            int isz = std::popcount(I_mask);
            if (isz < 2) continue;
            int target = (isz + 1) / 2;
            bool df=false, rf=false;
            for (int h=0; h<n; ++h) if ((I_mask>>h)&1) {
                if (greedy_forward(g, I_mask, h, 1) < target) df=true;
                if (greedy_forward(g, I_mask, h, 20) < target) rf=true;
            }
            if (df) d3_df++;
            if (rf) d3_rf++;
        }
    }
    std::cout << "2-conn delta>=3 n=8..14: graphs=" << d3_tot << " det_fails=" << d3_df << " rand20_fails=" << d3_rf << "\n";
    return 0;
}
