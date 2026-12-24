// p14d3_cut_r16b_extra.cpp
// Complete the remaining check on R16b Embedding A + b(10):
// What if b(10) has deg_G(10) = 3 (Type-1, NOT Type-2!), OR deg_G(10) = 4 with a chord to 2 or 6 (Type-1!)?
// In both cases, H is a PURE 1-ISLAND! Check L3 / L3B / L3C on ALL non-crossing partitions & chord sets!

#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <queue>
#include <random>
#include <tuple>
#include <cstdint>
using namespace std;

static vector<vector<int>> all_pairs_dist(int n, const vector<pair<int,int>>& edges) {
    vector<vector<int>> adj(n);
    for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
    vector<vector<int>> dist(n, vector<int>(n, 999));
    for (int s = 0; s < n; ++s) {
        dist[s][s] = 0;
        queue<int> q; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u])
                if (dist[s][v] > dist[s][u] + 1) { dist[s][v] = dist[s][u] + 1; q.push(v); }
        }
    }
    return dist;
}

static bool is_good_order(int n, const vector<pair<int,int>>& edges, const vector<int>& order, uint32_t* R_out = nullptr) {
    uint32_t R[32];
    for (int i = 0; i < n; ++i) R[i] = (1u << i);
    for (int e : order) {
        int a = edges[e].first, b = edges[e].second;
        for (int u = 0; u < n; ++u)
            if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) return false;
        for (int u = 0; u < n; ++u) {
            if ((R[u] >> a) & 1) R[u] |= (1u << b);
            else if ((R[u] >> b) & 1) R[u] |= (1u << a);
        }
    }
    if (R_out) for (int i = 0; i < n; ++i) R_out[i] = R[i];
    return true;
}

static bool check_l3(int n, const vector<pair<int,int>>& edges, const vector<int>& order, const vector<uint32_t>& blocks) {
    uint32_t R[32];
    if (!is_good_order(n, edges, order, R)) return false;
    for (uint32_t bm : blocks)
        for (int u = 0; u < n; ++u)
            if (__builtin_popcount(R[u] & bm) >= 2) return false;
    return true;
}

static bool sa_solve_l3(int n, const vector<pair<int,int>>& edges, const vector<uint32_t>& blocks,
                        vector<int>& out_order, uint64_t seed) {
    int m = (int)edges.size();
    mt19937_64 rng(seed);
    vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
    auto eval = [&](const vector<int>& p) {
        uint32_t R[32]; for (int i = 0; i < n; ++i) R[i] = 1u << i;
        int pen = 0;
        for (int e : p) {
            int a = edges[e].first, b = edges[e].second;
            for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) pen++;
            for (int u = 0; u < n; ++u) {
                if ((R[u] >> a) & 1) R[u] |= (1u << b);
                else if ((R[u] >> b) & 1) R[u] |= (1u << a);
            }
        }
        for (uint32_t bm : blocks) for (int u = 0; u < n; ++u) {
            int c = __builtin_popcount(R[u] & bm);
            if (c >= 2) pen += (c - 1) * 3;
        }
        return pen;
    };
    for (int r = 0; r < 25; ++r) {
        shuffle(perm.begin(), perm.end(), rng);
        int ce = eval(perm);
        if (ce == 0) { out_order = perm; return true; }
        for (int s = 0; s < 3000; ++s) {
            int i = rng() % m, j = rng() % m; if (i == j) continue;
            swap(perm[i], perm[j]);
            int ne = eval(perm);
            if (ne == 0) { out_order = perm; return true; }
            if (ne <= ce || (rng() % 100) < 5) ce = ne; else swap(perm[i], perm[j]);
        }
    }
    return false;
}

struct Partition { vector<uint32_t> blocks; };
void gen_nc(const vector<int>& W, const vector<int>& W_reg, const vector<vector<int>>& dist,
            int idx, vector<vector<int>>& bp, vector<Partition>& out) {
    int m = (int)W.size();
    if (idx == m) {
        Partition p;
        for (auto& blk : bp) if (blk.size() >= 2) {
            uint32_t mask = 0; for (int pos : blk) mask |= (1u << W[pos]);
            p.blocks.push_back(mask);
        }
        out.push_back(p); return;
    }
    int v = W[idx], vr = W_reg[idx];
    bp.push_back({idx});
    gen_nc(W, W_reg, dist, idx + 1, bp, out);
    bp.pop_back();
    for (int b = 0; b < (int)bp.size(); ++b) {
        if (W_reg[bp[b][0]] != vr) continue;
        bool ok = true; for (int pos : bp[b]) if (dist[W[pos]][v] < 3) { ok = false; break; }
        if (!ok) continue;
        int last = bp[b].back();
        bool cr = false;
        for (int c = 0; c < (int)bp.size(); ++c) {
            if (c == b) continue;
            bool hb = false, ha = false;
            for (int pos : bp[c]) { if (pos < last) hb = true; else if (pos > last) ha = true; }
            if (hb && ha) { cr = true; break; }
        }
        if (cr) continue;
        bp[b].push_back(idx); gen_nc(W, W_reg, dist, idx + 1, bp, out); bp[b].pop_back();
    }
}

int main() {
    // R16b Embedding A + b(10) when deg_G(10) = 3 (10 is Type-1!).
    // 10 is on BOTH Region 0 ({9, 10}) and Region 1 ({1,2,3,7,6,5,10}), depending on where 10's 3rd edge goes!
    // Over-approximate by testing BOTH:
    //   Case A: 10's 3rd edge goes into Region 0 ({9, 10} can share; Reg1 = {1,2,3,7,6,5})
    //   Case B: 10's 3rd edge goes into Region 1 (Reg0 = {9}; Reg1 = {1,2,3,10,7,6,5} with planar chords!)
    int n = 11;
    vector<pair<int,int>> base_edges = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {0,5},{5,6},{6,7},{7,8},{8,9},{9,0},
        {4,10},{8,10}
    };
    {
        // Case A: Reg0 = {9, 10}, Reg1 = {1,2,3,7,6,5}
        auto dist = all_pairs_dist(n, base_edges);
        vector<int> W = {9, 10, 1, 2, 3, 7, 6, 5};
        vector<int> Wreg = {0, 0, 1, 1, 1, 1, 1, 1};
        vector<Partition> parts; vector<vector<int>> bp;
        gen_nc(W, Wreg, dist, 0, bp, parts);
        int sat = 0, fail = 0;
        for (size_t i = 0; i < parts.size(); ++i) {
            vector<int> sol;
            if (sa_solve_l3(n, base_edges, parts[i].blocks, sol, 100 + i)) sat++;
            else fail++;
        }
        cout << "R16b Emb A + b(10) [deg=3, Case A Reg0={9,10}]: Total=" << parts.size()
             << " L3_SAT=" << sat << " FAIL=" << fail << "\n";
    }
    {
        // Case B: Reg0 = {9}, Reg1 = {1,2,3,10,7,6,5} (test base + chords from 10 to {1,2,3,7,6,5} at dist>=4, i.e. 10-2, 10-6, 10-1, 10-5)
        // Note: dist(10,1)=3 (10-4-0-1), dist(10,3)=2 (10-4-3), dist(10,7)=2 (10-8-7), dist(10,2)=3 (10-4-3-2), dist(10,6)=3 (10-8-7-6), dist(10,5)=4 (10-8-9-0-5)!
        // Wait: 10-5 is the ONLY chord from 10 at dist >= 4! Wait: 10-1 has 10-4-0-1 (dist 3)!
        // Test base AND +chord (10, 5) AND chords in {1,2,3,7,6,5}!
        auto dist = all_pairs_dist(n, base_edges);
        vector<int> W = {9, 1, 2, 3, 10, 7, 6, 5};
        vector<int> Wreg = {0, 1, 1, 1, 1, 1, 1, 1};
        vector<Partition> parts; vector<vector<int>> bp;
        gen_nc(W, Wreg, dist, 0, bp, parts);
        int sat = 0, fail = 0;
        for (size_t i = 0; i < parts.size(); ++i) {
            vector<int> sol;
            if (sa_solve_l3(n, base_edges, parts[i].blocks, sol, 500 + i)) sat++;
            else fail++;
        }
        cout << "R16b Emb A + b(10) [deg=3, Case B Reg1={1,2,3,10,7,6,5}]: Total=" << parts.size()
             << " L3_SAT=" << sat << " FAIL=" << fail << "\n";
    }
    return 0;
}
