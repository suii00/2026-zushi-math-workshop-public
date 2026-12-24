#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <queue>
#include <tuple>
#include <chrono>
#include <random>

using namespace std;

vector<vector<int>> all_pairs_dist(int n, const vector<pair<int,int>>& edges) {
    vector<vector<int>> adj(n);
    for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
    vector<vector<int>> dist(n, vector<int>(n, 999));
    for (int s = 0; s < n; ++s) {
        dist[s][s] = 0;
        queue<int> q; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u]) if (dist[s][v] > dist[s][u] + 1) { dist[s][v] = dist[s][u] + 1; q.push(v); }
        }
    }
    return dist;
}

void gen_chord_sets(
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

struct Partition { vector<uint32_t> blocks; };

void gen_nc_partitions(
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

bool check_order(int n, const vector<pair<int,int>>& edges, const vector<int>& order, const vector<uint32_t>& blocks) {
    uint32_t R[32];
    for (int i = 0; i < n; ++i) R[i] = 1u << i;
    for (int e : order) {
        int a = edges[e].first, b = edges[e].second;
        for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) return false;
        for (int u = 0; u < n; ++u) {
            if ((R[u] >> a) & 1) R[u] |= (1u << b);
            else if ((R[u] >> b) & 1) R[u] |= (1u << a);
        }
    }
    for (uint32_t bm : blocks)
        for (int u = 0; u < n; ++u)
            if (__builtin_popcount(R[u] & bm) >= 2) return false;
    return true;
}

bool find_order_sa(int n, const vector<pair<int,int>>& edges, const vector<uint32_t>& blocks, vector<int>& out_order, uint64_t seed) {
    int m = edges.size();
    mt19937_64 rng(seed);
    vector<int> perm(m);
    iota(perm.begin(), perm.end(), 0);
    auto eval = [&](const vector<int>& p) {
        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = 1u << i;
        int pen = 0;
        for (int e : p) {
            int a = edges[e].first, b = edges[e].second;
            for (int u = 0; u < n; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) pen++;
            for (int u = 0; u < n; ++u) {
                if ((R[u] >> a) & 1) R[u] |= (1u << b);
                else if ((R[u] >> b) & 1) R[u] |= (1u << a);
            }
        }
        for (uint32_t bm : blocks)
            for (int u = 0; u < n; ++u) {
                int c = __builtin_popcount(R[u] & bm);
                if (c >= 2) pen += (c - 1) * 3;
            }
        return pen;
    };
    for (int r = 0; r < 25; ++r) {
        shuffle(perm.begin(), perm.end(), rng);
        int ce = eval(perm);
        if (ce == 0) { out_order = perm; return true; }
        for (int step = 0; step < 6000; ++step) {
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

void run_sa_test(const string& name, int n, const vector<pair<int,int>>& base_edges, const vector<int>& deg_G, const vector<int>& outer_order) {
    cout << "==========================================================\n";
    cout << "Testing: " << name << " (n=" << n << ", m=" << base_edges.size() << ")\n";
    vector<int> deg_H(n, 0);
    for (auto [u, v] : base_edges) { deg_H[u]++; deg_H[v]++; }
    vector<int> base_ext(n, 0);
    for (int v = 0; v < n; ++v) {
        base_ext[v] = deg_G[v] - deg_H[v];
        if (base_ext[v] < 0 || base_ext[v] > 1) {
            cout << "  ERROR: v=" << v << " ext_deg=" << base_ext[v] << "\n";
            return;
        }
    }
    vector<int> active_outer;
    for (int v : outer_order) if (base_ext[v] > 0) active_outer.push_back(v);

    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_sets;
    vector<pair<int,int>> cur_chords;
    vector<int> cur_ext = base_ext;
    vector<pair<int,int>> cur_edges = base_edges;
    gen_chord_sets(n, active_outer, 0, cur_chords, cur_ext, cur_edges, chord_sets);

    long long total = 0, sat = 0, fail = 0;
    auto t0 = chrono::steady_clock::now();
    for (size_t ci = 0; ci < chord_sets.size(); ++ci) {
        auto& [es, rem_ext, chords_idx] = chord_sets[ci];
        auto dist = all_pairs_dist(n, es);
        vector<int> W, W_pos;
        for (int i = 0; i < (int)active_outer.size(); ++i)
            if (rem_ext[active_outer[i]] > 0) { W.push_back(active_outer[i]); W_pos.push_back(i); }
        vector<Partition> parts;
        vector<vector<int>> bp;
        gen_nc_partitions(W, W_pos, chords_idx, dist, 0, bp, parts);
        vector<vector<int>> cache;
        for (const auto& p : parts) {
            total++;
            bool ok = false;
            for (const auto& sol : cache) if (check_order(n, es, sol, p.blocks)) { ok = true; break; }
            if (!ok) {
                vector<int> sol;
                if (find_order_sa(n, es, p.blocks, sol, 42 + total) && check_order(n, es, sol, p.blocks)) {
                    ok = true;
                    cache.push_back(sol);
                }
            }
            if (ok) sat++;
            else {
                fail++;
                if (fail <= 3) {
                    cout << "  [SA-FAIL] ci=" << ci << " (+chords=" << chords_idx.size() << ") blocks:";
                    for (uint32_t bm : p.blocks) {
                        cout << " {";
                        for (int v = 0; v < n; ++v) if ((bm >> v) & 1) cout << v << ",";
                        cout << "}";
                    }
                    cout << "\n";
                }
            }
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "  Chord sets=" << chord_sets.size() << " | Total=" << total << " SAT=" << sat << " SA-FAIL=" << fail << " (" << sec << "s)\n";
    if (fail == 0) cout << "  >>> 100% REDUCIBLE BY LEMMA 3! <<<\n";
}

int main() {
    // Config A: P=(4,4,4,3,3) (0-1-2-3-4-0, deg 4 at 0,1,2) + Q1=(4,4,3,3,3) on (0,1) + Q2=(4,4,3,3,3) on (1,2)
    // Q1: 0-1-5-6-7-0, Q2: 1-2-8-9-5-1 (5 is shared 3-vertex adj to 1!)
    // Outer order: 0, 7, 6, 9, 8, 2, 3, 4 (1 has deg_H=3 -> ext 1? Wait: 1 is INTERNAL? No, 1 has neighbors 0,2,5 -> 4th edge goes between 6-5-9 side! Wait: 1 is enclosed if Q1,Q2 share (1,5)! So 1's 4th edge cannot cross Q1 or Q2 -> impossible for Q1,Q2 to share (1,5) unless 1 has deg 3! Good catch! For deg(1)=4, Q1 and Q2 DON'T share (1,5)!)
    // Actually if 1 has deg 4, its 4 edges are (1,0), (1,2), (1,5), (1,8) where Q1=(0,1,5,6,7) and Q2=(1,2,9,10,8) -> deg_H(1)=4, ext_deg(1)=0!
    run_sa_test("Config A: (4,4,4,3,3) + two (4,4,3,3,3) on its two (4,4)-edges", 11,
        {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {1,5},{5,6},{6,7},{7,0},
            {1,8},{8,9},{9,10},{10,2}
        },
        {4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3},
        {0, 7, 6, 5, 8, 9, 10, 2, 3, 4});

    // Config C: (4,4,3,3,3) (0-1-2-3-4-0, deg 4 at 0,1) + F1=(4,3^4) on (0,4) + F2=(4,3^4) on (1,2)
    // F1: 0-4-5-6-7-0, F2: 1-2-8-9-10-1
    run_sa_test("Config C: (4,4,3,3,3) + two (4,3^4) on its two (4,3)-edges", 11,
        {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {4,5},{5,6},{6,7},{7,0},
            {2,8},{8,9},{9,10},{10,1}
        },
        {4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3},
        {0, 1, 10, 9, 8, 3, 5, 6, 7});

    // Config D: (4,3,4,3,3) (0-1-2-3-4-0, deg 4 at 0,2) + F1=(4,3^4) on (0,4) + F2=(4,3^4) on (2,3)
    // F1: 0-4-5-6-7-0, F2: 2-3-8-9-10-2
    run_sa_test("Config D: (4,3,4,3,3) + two (4,3^4) on (0,4) and (2,3) [same-side]", 11,
        {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {4,5},{5,6},{6,7},{7,0},
            {3,8},{8,9},{9,10},{10,2}
        },
        {4, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3},
        {0, 1, 2, 10, 9, 8, 5, 6, 7});

    // Config E: (4,3,4,3,3) (0-1-2-3-4-0, deg 4 at 0,2) + F1=(4,3^4) on (0,1) + F2=(4,3^4) on (2,1)
    // Here 1 has deg 3, so F1 and F2 share edge (1,5)!
    // F1: 0-1-5-6-7-0, F2: 2-1-5-8-9-2 (wait: 5 has deg 3 -> 1,6,8 -> ext_deg=0!)
    run_sa_test("Config E: (4,3,4,3,3) + two (4,3^4) meeting at middle 3-vtx 1", 10,
        {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {1,5},{5,6},{6,7},{7,0},
            {5,8},{8,9},{9,2}
        },
        {4, 3, 4, 3, 3, 3, 3, 3, 3, 3},
        {0, 7, 6, 8, 9, 2, 3, 4});

    return 0;
}
