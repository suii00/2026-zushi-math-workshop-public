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
    for (auto [u, v] : edges) {
        adj[u].push_back(v);
        adj[v].push_back(u);
    }
    vector<vector<int>> dist(n, vector<int>(n, 999));
    for (int s = 0; s < n; ++s) {
        dist[s][s] = 0;
        queue<int> q;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u]) {
                if (dist[s][v] > dist[s][u] + 1) {
                    dist[s][v] = dist[s][u] + 1;
                    q.push(v);
                }
            }
        }
    }
    return dist;
}

void gen_chord_sets(
    int n,
    const vector<int>& outer_order,
    int start_idx,
    vector<pair<int,int>>& cur_chords_idx,
    vector<int>& cur_ext_deg,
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
            for (auto [a, b] : cur_chords_idx) {
                if ((a < i && i < b && b < j) || (i < a && a < j && j < b)) {
                    crosses = true;
                    break;
                }
            }
            if (crosses) continue;

            cur_chords_idx.push_back({i, j});
            cur_ext_deg[u]--;
            cur_ext_deg[v]--;
            cur_edges.push_back({u, v});
            gen_chord_sets(n, outer_order, i, cur_chords_idx, cur_ext_deg, cur_edges, results);
            cur_edges.pop_back();
            cur_ext_deg[u]++;
            cur_ext_deg[v]++;
            cur_chords_idx.pop_back();
        }
    }
}

struct Partition {
    vector<uint32_t> blocks;
};

void gen_nc_partitions(
    const vector<int>& W,
    const vector<int>& W_outer_pos,
    const vector<pair<int,int>>& chords_idx,
    const vector<vector<int>>& dist,
    int idx,
    vector<vector<int>>& blocks_pos,
    vector<Partition>& out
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
    int v = W[idx];
    int v_opos = W_outer_pos[idx];

    blocks_pos.push_back({idx});
    gen_nc_partitions(W, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
    blocks_pos.pop_back();

    for (int b = 0; b < (int)blocks_pos.size(); ++b) {
        bool dist_ok = true;
        for (int pos : blocks_pos[b]) {
            if (dist[W[pos]][v] < 3) {
                dist_ok = false;
                break;
            }
        }
        if (!dist_ok) continue;

        int last_b = blocks_pos[b].back();
        int u_opos = W_outer_pos[last_b];
        bool crosses_chord = false;
        for (auto [ca, cb] : chords_idx) {
            bool u_in = (ca < u_opos && u_opos < cb);
            bool v_in = (ca < v_opos && v_opos < cb);
            if (u_in != v_in) {
                crosses_chord = true;
                break;
            }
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
            if (has_before && has_after) {
                crosses = true;
                break;
            }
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
        for (int u = 0; u < n; ++u) {
            bool ha = (R[u] >> a) & 1;
            bool hb = (R[u] >> b) & 1;
            if (ha && hb) return false;
        }
        for (int u = 0; u < n; ++u) {
            bool ha = (R[u] >> a) & 1;
            bool hb = (R[u] >> b) & 1;
            if (ha) R[u] |= (1u << b);
            else if (hb) R[u] |= (1u << a);
        }
    }
    for (uint32_t bm : blocks) {
        for (int u = 0; u < n; ++u) {
            if (__builtin_popcount(R[u] & bm) >= 2) return false;
        }
    }
    return true;
}

bool find_order_sa(int n, const vector<pair<int,int>>& edges, const vector<uint32_t>& blocks, vector<int>& out_order, uint64_t seed = 42, int restarts = 30, int steps = 8000) {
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
            for (int u = 0; u < n; ++u) {
                bool ha = (R[u] >> a) & 1;
                bool hb = (R[u] >> b) & 1;
                if (ha && hb) pen++;
            }
            for (int u = 0; u < n; ++u) {
                bool ha = (R[u] >> a) & 1;
                bool hb = (R[u] >> b) & 1;
                if (ha) R[u] |= (1u << b);
                else if (hb) R[u] |= (1u << a);
            }
        }
        for (uint32_t bm : blocks) {
            for (int u = 0; u < n; ++u) {
                int c = __builtin_popcount(R[u] & bm);
                if (c >= 2) pen += (c - 1) * 3;
            }
        }
        return pen;
    };
    for (int r = 0; r < restarts; ++r) {
        shuffle(perm.begin(), perm.end(), rng);
        int ce = eval(perm);
        if (ce == 0) { out_order = perm; return true; }
        for (int step = 0; step < steps; ++step) {
            int i = rng() % m, j = rng() % m;
            if (i == j) continue;
            swap(perm[i], perm[j]);
            int ne = eval(perm);
            if (ne == 0) { out_order = perm; return true; }
            if (ne <= ce || (rng() % 100) < 5) { ce = ne; }
            else swap(perm[i], perm[j]);
        }
    }
    return false;
}

int main() {
    // H16: Wall B! A single (4,3,3,3,3)-5-face F'=(v, u1, u2, u3, u4)
    // surrounded by FIVE (4,3,4,3,3)-5-faces:
    //   A=(u1, u2, w2, p1, w1)
    //   B=(u2, u3, w3, p2, w2)
    //   C=(u3, u4, w4, p3, w3)
    //   D=(v, u1, w1, q1, q2)
    //   E=(v, u4, w4, r1, r2)
    // Vertices (16):
    // 0: v (deg 4 in G, deg 4 in H16 -> ext 0)
    // 1: u1, 2: u2, 3: u3, 4: u4 (deg 3 in G, deg 3 in H16 -> ext 0)
    // Outer boundary in cyclic order (excluding v which has ext=0, though v is between r2(15) and q2(5)):
    // 5: q2(d3), 6: q1(d3), 7: w1(d4), 8: p1(d3), 9: w2(d4), 10: p2(d3), 11: w3(d4), 12: p3(d3), 13: w4(d4), 14: r1(d3), 15: r2(d3)
    int n = 16;
    vector<pair<int,int>> base_edges = {
        // F'
        {0,1}, {1,2}, {2,3}, {3,4}, {4,0},
        // spokes from u1..u4 to w1..w4
        {1,7}, {2,9}, {3,11}, {4,13},
        // spokes from v to q2, r2
        {0,5}, {0,15},
        // outer path q2 - q1 - w1 - p1 - w2 - p2 - w3 - p3 - w4 - r1 - r2
        {5,6}, {6,7}, {7,8}, {8,9}, {9,10}, {10,11}, {11,12}, {12,13}, {13,14}, {14,15}
    };
    vector<int> base_ext_deg = {0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
    vector<int> outer_order = {5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};

    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_sets;
    vector<pair<int,int>> cur_chords;
    vector<int> cur_ext = base_ext_deg;
    vector<pair<int,int>> cur_edges = base_edges;
    gen_chord_sets(n, outer_order, 0, cur_chords, cur_ext, cur_edges, chord_sets);

    cout << "H16 (Wall B): Generated " << chord_sets.size() << " planar girth>=5 chord sets.\n";

    long long total_cases = 0, sat_cases = 0, fail_cases = 0;
    auto t0 = chrono::steady_clock::now();

    for (size_t ci = 0; ci < chord_sets.size(); ++ci) {
        auto& [edges, rem_ext, chords_idx] = chord_sets[ci];
        auto dist = all_pairs_dist(n, edges);
        vector<int> W, W_pos;
        for (int i = 0; i < (int)outer_order.size(); ++i) {
            if (rem_ext[outer_order[i]] > 0) {
                W.push_back(outer_order[i]);
                W_pos.push_back(i);
            }
        }
        vector<Partition> parts;
        vector<vector<int>> bp;
        gen_nc_partitions(W, W_pos, chords_idx, dist, 0, bp, parts);

        vector<vector<int>> cached_sols;
        for (const auto& p : parts) {
            total_cases++;
            bool ok = false;
            for (const auto& sol : cached_sols) {
                if (check_order(n, edges, sol, p.blocks)) { ok = true; break; }
            }
            if (!ok) {
                vector<int> sa_sol;
                if (find_order_sa(n, edges, p.blocks, sa_sol, 100 + total_cases) && check_order(n, edges, sa_sol, p.blocks)) {
                    ok = true;
                    cached_sols.push_back(sa_sol);
                }
            }
            if (ok) sat_cases++;
            else {
                fail_cases++;
                if (fail_cases <= 5) {
                    cout << "  SA-FAIL on chord_set " << ci << " (chords=" << chords_idx.size() << ", blocks=" << p.blocks.size() << ")\n";
                }
            }
        }
    }
    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "DONE in " << sec << " s!\n";
    cout << "Total cases=" << total_cases << " SAT=" << sat_cases << " SA-FAIL=" << fail_cases << "\n";
    return 0;
}
