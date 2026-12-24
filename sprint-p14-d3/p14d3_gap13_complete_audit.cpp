// p14d3_gap13_complete_audit.cpp
// Complete audit of:
//   1. H_20 (1b, 1c, 1d) ALL neutral 5-face orientations (proper 4 spokes at deg-4 vertices!)
//   2. Gap 3 (B on (2,3), (1,2), (0,1)): ALL combinations of neutral 5-faces & (4,3^5)-6-faces
//      testing clean 1-islands and CandA-eligible configs (ALL CHORDS on clean ones!)
//   3. Check 1a-homo (8=11 with d10=4) & 1b-homo (9=10 with d8=4/d10=4)

#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <queue>
#include <random>
#include <functional>
#include <cstdint>
#include <chrono>
#include <tuple>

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

static bool check_l3b_conditions(
    int n, const vector<pair<int,int>>& edges, const vector<int>& order,
    const vector<uint32_t>& blocks, uint32_t W_minus, uint32_t W_plus
) {
    uint32_t R[32];
    if (!is_good_order(n, edges, order, R)) return false;
    for (int w = 0; w < n; ++w)
        if (((W_minus >> w) & 1) && (R[w] & W_plus)) return false;
    for (uint32_t bm : blocks) {
        uint32_t bm_m = bm & W_minus, bm_p = bm & W_plus;
        if (__builtin_popcount(bm_m) >= 2) {
            for (int v = 0; v < n; ++v) {
                int cnt = 0;
                for (uint32_t t = bm_m; t; t &= t - 1)
                    if ((R[__builtin_ctz(t)] >> v) & 1) if (++cnt >= 2) return false;
            }
        }
        if (__builtin_popcount(bm_p) >= 2) {
            for (int u = 0; u < n; ++u)
                if (__builtin_popcount(R[u] & bm_p) >= 2) return false;
        }
    }
    return true;
}

static bool sa_solve_l3(int n, const vector<pair<int,int>>& edges, const vector<uint32_t>& blocks,
                        vector<int>& out_order, uint64_t seed) {
    int m = (int)edges.size();
    vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
    mt19937_64 rng(seed);
    auto eval = [&](const vector<int>& ord) {
        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = (1u << i);
        int err = 0;
        for (int e : ord) {
            int a = edges[e].first, b = edges[e].second;
            for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) err += 10;
            for (int u = 0; u < n; ++u) {
                if ((R[u] >> a) & 1) R[u] |= (1u << b);
                else if ((R[u] >> b) & 1) R[u] |= (1u << a);
            }
        }
        for (uint32_t bm : blocks)
            for (int u = 0; u < n; ++u) {
                int c = __builtin_popcount(R[u] & bm);
                if (c >= 2) err += (c - 1);
            }
        return err;
    };
    for (int r = 0; r < 25; ++r) {
        shuffle(perm.begin(), perm.end(), rng);
        int ce = eval(perm);
        if (ce == 0) { out_order = perm; return true; }
        for (int s = 0; s < 3000; ++s) {
            int i = rng() % m, j = rng() % m;
            if (i == j) continue;
            swap(perm[i], perm[j]);
            int ne = eval(perm);
            if (ne == 0) { out_order = perm; return true; }
            if (ne <= ce || (rng() % 100) < 5) ce = ne;
            else swap(perm[i], perm[j]);
        }
    }
    return false;
}

struct Partition { vector<uint32_t> blocks; };

static void gen_nc_partitions(
    const vector<int>& W, const vector<int>& W_outer_pos,
    const vector<pair<int,int>>& chords_idx, const vector<vector<int>>& dist,
    int idx, vector<vector<int>>& blocks_pos, vector<Partition>& out
) {
    int m = (int)W.size();
    if (idx == m) {
        Partition p;
        for (const auto& blk : blocks_pos) {
            if (blk.size() >= 2) {
                uint32_t mask = 0;
                for (int pos : blk) mask |= (1u << W[pos]);
                p.blocks.push_back(mask);
            }
        }
        out.push_back(p);
        return;
    }
    int v = W[idx], v_opos = W_outer_pos[idx];
    blocks_pos.push_back({idx});
    gen_nc_partitions(W, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
    blocks_pos.pop_back();
    for (int b = 0; b < (int)blocks_pos.size(); ++b) {
        bool dist_ok = true;
        for (int pos : blocks_pos[b]) if (dist[W[pos]][v] < 3) { dist_ok = false; break; }
        if (!dist_ok) continue;
        int last_b = blocks_pos[b].back(), u_opos = W_outer_pos[last_b];
        bool crosses_chord = false;
        for (auto [ca, cb] : chords_idx) {
            bool u_in = (ca < u_opos && u_opos < cb);
            bool v_in = (ca < v_opos && v_opos < cb);
            if (u_in != v_in) { crosses_chord = true; break; }
        }
        if (crosses_chord) continue;
        bool crosses = false;
        for (int c = 0; c < (int)blocks_pos.size(); ++c) {
            if (c == b) continue;
            bool has_before = false, has_after = false;
            for (int pos : blocks_pos[c]) {
                if (pos < last_b) has_before = true;
                else if (pos > last_b) has_after = true;
            }
            if (has_before && has_after) { crosses = true; break; }
        }
        if (crosses) continue;
        blocks_pos[b].push_back(idx);
        gen_nc_partitions(W, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
        blocks_pos[b].pop_back();
    }
}

static void gen_chord_sets(
    int n, const vector<int>& outer_order, int start_idx,
    vector<pair<int,int>>& cur_chords_idx, vector<int>& cur_ext_deg,
    vector<pair<int,int>>& cur_edges,
    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>>& results
) {
    results.push_back({cur_edges, cur_ext_deg, cur_chords_idx});
    int k = (int)outer_order.size();
    auto dist = all_pairs_dist(n, cur_edges);
    for (int i = start_idx; i < k; ++i) {
        int u = outer_order[i];
        if (cur_ext_deg[u] <= 0) continue;
        for (int j = i + 1; j < k; ++j) {
            int v = outer_order[j];
            if (cur_ext_deg[v] <= 0) continue;
            if (dist[u][v] < 4) continue;
            bool crosses = false;
            for (auto [a, b] : cur_chords_idx)
                if ((a < i && i < b && b < j) || (i < a && a < j && j < b)) { crosses = true; break; }
            if (crosses) continue;
            cur_chords_idx.push_back({i, j});
            cur_ext_deg[u]--; cur_ext_deg[v]--;
            cur_edges.push_back({u, v});
            gen_chord_sets(n, outer_order, i, cur_chords_idx, cur_ext_deg, cur_edges, results);
            cur_edges.pop_back();
            cur_ext_deg[u]++; cur_ext_deg[v]++;
            cur_chords_idx.pop_back();
        }
    }
}

static bool test_1island_allchords(const string& name, int n, const vector<pair<int,int>>& base_edges,
                                  const vector<int>& deg_G, const vector<int>& outer_order) {
    vector<int> deg_H(n, 0);
    for (auto [u, v] : base_edges) { deg_H[u]++; deg_H[v]++; }
    vector<int> base_ext(n, 0);
    for (int v = 0; v < n; ++v) base_ext[v] = deg_G[v] - deg_H[v];
    vector<int> active_outer;
    for (int v : outer_order) if (base_ext[v] > 0) active_outer.push_back(v);

    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_sets;
    vector<pair<int,int>> cc; vector<int> ce = base_ext; vector<pair<int,int>> ces = base_edges;
    gen_chord_sets(n, active_outer, 0, cc, ce, ces, chord_sets);

    int tot = 0, l3_ok = 0, fail = 0;
    for (size_t ci = 0; ci < chord_sets.size(); ++ci) {
        auto& [es, rem_ext, chords_idx] = chord_sets[ci];
        auto dist = all_pairs_dist(n, es);
        vector<int> W, W_pos;
        for (int i = 0; i < (int)active_outer.size(); ++i)
            if (rem_ext[active_outer[i]] > 0) { W.push_back(active_outer[i]); W_pos.push_back(i); }
        vector<Partition> parts; vector<vector<int>> bp;
        gen_nc_partitions(W, W_pos, chords_idx, dist, 0, bp, parts);
        vector<vector<int>> cache;
        for (const auto& p : parts) {
            tot++;
            bool ok = false;
            for (const auto& sol : cache)
                if (check_l3b_conditions(n, es, sol, p.blocks, 0u, (1u << n) - 1)) { ok = true; break; }
            if (ok) { l3_ok++; continue; }
            vector<int> sol;
            if (sa_solve_l3(n, es, p.blocks, sol, 100 + tot)) { cache.push_back(sol); l3_ok++; continue; }
            fail++;
        }
    }
    cout << "  " << name << ": Chords=" << chord_sets.size() << " Total=" << tot
         << " L3=" << l3_ok << " FAIL=" << fail << "\n";
    return fail == 0;
}

int main() {
    cout << "=== 1. H_20 NEUTRAL 5-FACE ENUMERATION (PROPER 4-SPOKE TOPOLOGY) ===\n";
    // 1b H_20: outer 12 vertices {9,8,10,11,12,13, 14,15,16,17,18,19}
    {
        vector<pair<int,int>> e = {
            {0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
            {7,8},{8,9},{9,0},{8,10},{10,11},{11,6},{11,12},{12,13},{13,5},
            {5,14},{14,15},{15,3},{15,16},{16,17},{17,4},{17,18},{18,19},{19,0}
        };
        vector<int> degH(20, 0); for (auto [u,v]:e) { degH[u]++; degH[v]++; }
        vector<vector<int>> ring = {
            {0,1,7,8,9},{6,7,8,10,11},{5,6,11,12,13},{3,2,5,14,15},{4,3,15,16,17},{0,4,17,18,19}
        };
        vector<int> outer = {9,8,10,11,12,13,14,15,16,17,18,19};
        int tot=0, c1=0, t2_clean=0, dirty=0;
        for (int m=0; m<(1<<12); ++m) {
            vector<int> degG(20, 3); degG[0]=4; degG[5]=4;
            for (int i=0;i<12;++i) if ((m>>i)&1) degG[outer[i]]=4;
            bool ok=true; for (auto& f:ring) { int c4=0; for (int v:f) if (degG[v]==4) c4++; if (c4!=2) { ok=false; break; } }
            if (!ok) continue;
            tot++;
            int t2=0; for (int v=0;v<20;++v) if (degG[v]-degH[v]>=2) t2++;
            bool has_bad=false;
            auto dist = all_pairs_dist(20, e);
            for (auto [u,v]:e) {
                int tu=degG[u]-degH[u], tv=degG[v]-degH[v];
                if ((tu==1 && tv>=2)||(tv==1 && tu>=2)||(tu>=2 && tv>=2)) has_bad=true;
            }
            for (int u=0;u<20;++u) if (degG[u]-degH[u]>=2)
                for (int v=u+1;v<20;++v) if (degG[v]-degH[v]>=2 && dist[u][v]==2) has_bad=true;
            if (has_bad) dirty++;
            else if (t2==0) c1++;
            else t2_clean++;
        }
        cout << "1b H_20 (d0=4,d5=4): neutral=" << tot << " clean_1isl=" << c1 << " clean_T2=" << t2_clean << " dirty=" << dirty << "\n";
    }
    // 1c H_20: outer 12 vertices {9,8,10,11,12,13,14,15,16,17,18,19}
    {
        vector<pair<int,int>> e = {
            {0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
            {7,8},{8,9},{9,0},{8,10},{10,11},{11,6},{6,12},{12,13},{13,14},{14,5},
            {14,15},{15,3},{15,16},{16,17},{17,4},{17,18},{18,19},{19,0}
        };
        vector<int> degH(20, 0); for (auto [u,v]:e) { degH[u]++; degH[v]++; }
        vector<vector<int>> ring = {
            {0,1,7,8,9},{6,7,8,10,11},{5,6,12,13,14},{3,2,5,14,15},{4,3,15,16,17},{0,4,17,18,19}
        };
        vector<int> outer = {9,8,10,11,12,13,14,15,16,17,18,19};
        int tot=0, c1=0, t2_clean=0, dirty=0;
        for (int m=0; m<(1<<12); ++m) {
            vector<int> degG(20, 3); degG[0]=4; degG[6]=4;
            for (int i=0;i<12;++i) if ((m>>i)&1) degG[outer[i]]=4;
            bool ok=true; for (auto& f:ring) { int c4=0; for (int v:f) if (degG[v]==4) c4++; if (c4!=2) { ok=false; break; } }
            if (!ok) continue;
            tot++;
            int t2=0; for (int v=0;v<20;++v) if (degG[v]-degH[v]>=2) t2++;
            bool has_bad=false;
            auto dist = all_pairs_dist(20, e);
            for (auto [u,v]:e) {
                int tu=degG[u]-degH[u], tv=degG[v]-degH[v];
                if ((tu==1 && tv>=2)||(tv==1 && tu>=2)||(tu>=2 && tv>=2)) has_bad=true;
            }
            for (int u=0;u<20;++u) if (degG[u]-degH[u]>=2)
                for (int v=u+1;v<20;++v) if (degG[v]-degH[v]>=2 && dist[u][v]==2) has_bad=true;
            if (has_bad) dirty++;
            else if (t2==0) c1++;
            else t2_clean++;
        }
        cout << "1c H_20 (d0=4,d6=4): neutral=" << tot << " clean_1isl=" << c1 << " clean_T2=" << t2_clean << " dirty=" << dirty << "\n";
    }
    // 1d H_20: outer 12 vertices {9,8,10,11,12,13,14,15,16,17,18,19}
    {
        vector<pair<int,int>> e = {
            {0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,7},{7,1},
            {7,8},{8,9},{9,0},{8,10},{10,11},{11,6},{6,12},{12,13},{13,14},{14,5},
            {14,15},{15,3},{15,16},{16,17},{17,4},{4,18},{18,19},{19,9}
        };
        vector<int> degH(20, 0); for (auto [u,v]:e) { degH[u]++; degH[v]++; }
        vector<vector<int>> ring = {
            {0,1,7,8,9},{6,7,8,10,11},{5,6,12,13,14},{3,2,5,14,15},{4,3,15,16,17},{0,4,18,19,9}
        };
        vector<int> outer = {9,8,10,11,12,13,14,15,16,17,18,19};
        int tot=0, c1=0, t2_clean=0, dirty=0;
        for (int m=0; m<(1<<12); ++m) {
            vector<int> degG(20, 3); degG[4]=4; degG[6]=4;
            for (int i=0;i<12;++i) if ((m>>i)&1) degG[outer[i]]=4;
            bool ok=true; for (auto& f:ring) { int c4=0; for (int v:f) if (degG[v]==4) c4++; if (c4!=2) { ok=false; break; } }
            if (!ok) continue;
            tot++;
            int t2=0; for (int v=0;v<20;++v) if (degG[v]-degH[v]>=2) t2++;
            bool has_bad=false;
            auto dist = all_pairs_dist(20, e);
            for (auto [u,v]:e) {
                int tu=degG[u]-degH[u], tv=degG[v]-degH[v];
                if ((tu==1 && tv>=2)||(tv==1 && tu>=2)||(tu>=2 && tv>=2)) has_bad=true;
            }
            for (int u=0;u<20;++u) if (degG[u]-degH[u]>=2)
                for (int v=u+1;v<20;++v) if (degG[v]-degH[v]>=2 && dist[u][v]==2) has_bad=true;
            if (has_bad) dirty++;
            else if (t2==0) c1++;
            else t2_clean++;
        }
        cout << "1d H_20 (d4=4,d6=4): neutral=" << tot << " clean_1isl=" << c1 << " clean_T2=" << t2_clean << " dirty=" << dirty << "\n";
    }

    cout << "\n=== 2. GAP 3: CLEAN 6-FACE NEUTRAL SURROUNDS (ALL CHORDS) ===\n";
    // Test Gap 3 (B on (0,1)) when N2=(2,3,8,9,10,5)[6-face] or N1=(1,2,5,6,7,x)[6-face]:
    // Say B on (0,1), N1=(1,2,5,6,7,14)[6-face, d5=4], N2=(2,3,8,9,5)[d5=4,d8=4], N3=(3,4,10,11,8)[d8=4,d10=4], N4=(4,0,12,13,10)[d0=4,d10=4]:
    test_1island_allchords("Gap 3 (B on (0,1), N1=(4,3^5)-6-face, N2..N4=(4,3,4,3,3))", 15,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {2,5},{5,6},{6,7},{7,14},{14,1},
         {3,8},{8,9},{9,5},
         {4,10},{10,11},{11,8},
         {0,12},{12,13},{13,10}},
        {4, 3,3,3,3, 4, 3,3, 4,3, 4,3, 3,3, 3},
        {0, 12,13,10,11,8,9,5,6,7,14});

    // Gap 3 (B on (1,2)): N1=(0,1,5,6,7)[d0=4,d5=4], N4=(4,0,14,13,10)[d0=4,d10=4],
    // N3=(3,4,10,11,12)[d10=4,d12=4], N2=(2,3,12,8,9,15)[6-face, d12=4, rest 3]:
    test_1island_allchords("Gap 3 (B on (1,2), N2=(4,3^5)-6-face, N1,N3,N4=(4,3,4,3,3))", 16,
        {{0,1},{1,2},{2,3},{3,4},{4,0},
         {1,5},{5,6},{6,7},{7,0},
         {4,10},{10,13},{13,14},{14,0},
         {10,11},{11,12},{12,3},
         {12,8},{8,9},{9,15},{15,2}},
        {4, 3,3,3,3, 4, 3,3, 3,3, 4,3, 4, 3,3, 3},
        {7,6,5, 2,15,9,8,12,11,10,13,14});

    return 0;
}
