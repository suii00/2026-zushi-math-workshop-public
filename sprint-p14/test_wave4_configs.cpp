#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <queue>
#include <tuple>
#include <chrono>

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

struct Lemma3Solver {
    int n, m;
    vector<pair<int,int>> edges;
    vector<uint32_t> v_block_other;
    vector<uint32_t> edge_adj_mask;
    long long nodes_visited;
    long long max_nodes;
    bool timed_out;

    bool init_and_solve(int _n, const vector<pair<int,int>>& _edges, const vector<uint32_t>& blocks, long long _max_nodes = 5000000) {
        n = _n; edges = _edges; m = (int)edges.size();
        v_block_other.assign(n, 0);
        for (uint32_t bm : blocks)
            for (int v = 0; v < n; ++v) if ((bm >> v) & 1) v_block_other[v] = bm ^ (1u << v);
        edge_adj_mask.assign(m, 0);
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j)
                if (i != j && (edges[i].first == edges[j].first || edges[i].first == edges[j].second ||
                               edges[i].second == edges[j].first || edges[i].second == edges[j].second))
                    edge_adj_mask[i] |= (1u << j);
        nodes_visited = 0;
        max_nodes = _max_nodes;
        timed_out = false;
        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = (1u << i);
        return dfs(0, 0u, -1, R);
    }

    bool dfs(int depth, uint32_t used_mask, int prev_e, const uint32_t* R) {
        if (depth == m) return true;
        nodes_visited++;
        if (nodes_visited > max_nodes) { timed_out = true; return false; }
        uint32_t unused = ((1u << m) - 1u) ^ used_mask;
        for (uint32_t tmp = unused; tmp; tmp &= tmp - 1) {
            int e = __builtin_ctz(tmp);
            int a = edges[e].first, b = edges[e].second;
            uint32_t ab = (1u << a) | (1u << b);
            uint32_t oa = v_block_other[a], ob = v_block_other[b];
            for (int u = 0; u < n; ++u) {
                uint32_t ru = R[u];
                if ((ru & ab) == ab) return false;
                if (((ru >> a) & 1) && (ru & ob)) return false;
                if (((ru >> b) & 1) && (ru & oa)) return false;
            }
        }
        uint32_t prev_adj = (prev_e >= 0) ? edge_adj_mask[prev_e] : 0u;
        for (uint32_t tmp = unused; tmp; tmp &= tmp - 1) {
            int e = __builtin_ctz(tmp);
            if (prev_e >= 0 && e < prev_e && !((prev_adj >> e) & 1)) continue;
            int a = edges[e].first, b = edges[e].second;
            uint32_t newR[32];
            for (int u = 0; u < n; ++u) {
                uint32_t ru = R[u];
                if ((ru >> a) & 1) ru |= (1u << b);
                else if ((ru >> b) & 1) ru |= (1u << a);
                newR[u] = ru;
            }
            if (dfs(depth + 1, used_mask | (1u << e), e, newR)) return true;
            if (timed_out) return false;
        }
        return false;
    }
};

void test_cfg(const string& name, int n, const vector<pair<int,int>>& edges, const vector<int>& deg_G, const vector<int>& outer_order) {
    cout << "==========================================================\n";
    cout << "Testing: " << name << " (n=" << n << ", m=" << edges.size() << ")\n";
    vector<int> deg_H(n, 0);
    for (auto [u, v] : edges) { deg_H[u]++; deg_H[v]++; }
    vector<int> ext_deg(n, 0);
    for (int v = 0; v < n; ++v) {
        ext_deg[v] = deg_G[v] - deg_H[v];
        if (ext_deg[v] < 0 || ext_deg[v] > 1) {
            cout << "  ERROR: v=" << v << " ext_deg=" << ext_deg[v] << "\n";
            return;
        }
    }
    vector<int> active_outer;
    for (int v : outer_order) if (ext_deg[v] > 0) active_outer.push_back(v);

    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_sets;
    vector<pair<int,int>> cur_chords;
    vector<int> cur_ext = ext_deg;
    vector<pair<int,int>> cur_edges = edges;
    gen_chord_sets(n, active_outer, 0, cur_chords, cur_ext, cur_edges, chord_sets);

    int total = 0, sat = 0, unsat = 0, timeout = 0;
    for (size_t ci = 0; ci < chord_sets.size(); ++ci) {
        auto& [es, rem_ext, chords_idx] = chord_sets[ci];
        vector<int> W, W_pos;
        for (int i = 0; i < (int)active_outer.size(); ++i) {
            if (rem_ext[active_outer[i]] > 0) {
                W.push_back(active_outer[i]);
                W_pos.push_back(i);
            }
        }
        auto dist = all_pairs_dist(n, es);
        vector<Partition> parts;
        vector<vector<int>> bp;
        gen_nc_partitions(W, W_pos, chords_idx, dist, 0, bp, parts);
        for (const auto& p : parts) {
            total++;
            Lemma3Solver solver;
            bool ok = solver.init_and_solve(n, es, p.blocks);
            if (ok) sat++;
            else if (solver.timed_out) timeout++;
            else {
                unsat++;
                if (unsat <= 5) {
                    cout << "  [UNSAT] ci=" << ci << " (+chords=" << (es.size()-edges.size()) << ") blocks:";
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
    cout << "  Chord sets=" << chord_sets.size() << " | Total=" << total << " SAT=" << sat << " UNSAT=" << unsat << " TO=" << timeout << "\n";
    if (unsat == 0 && timeout == 0) cout << "  >>> 100% REDUCIBLE BY LEMMA 3! <<<\n";
}

int main() {
    // 1. (3,3,3,3,3,3)-6-face
    test_cfg("(3,3,3,3,3,3)-6-face", 6,
        {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0}},
        {3,3,3,3,3,3},
        {0,1,2,3,4,5});

    // 2. (4,3,3,3,3)-5-face adjacent to (3,3,3,3,3,3)-6-face on a (3,3)-edge!
    // Wait: 4-vertex has deg 2 in H -> ext_deg=2, so EXCLUDE 4-vertex? No, then its 2 nbrs have ext_deg=2.
    // What about (4,3,3,3,3)-5-face adj to (4,3,3,3,3,3)-6-face? No, (3^6) is already tested above!

    // 3. (3,3,3,3,3,3,3)-7-face (just curious!)
    test_cfg("(3^7)-7-face", 7,
        {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,0}},
        {3,3,3,3,3,3,3},
        {0,1,2,3,4,5,6});

    // 4. Two (4,3,3,3,3)-5-faces sharing a (3,3)-edge? Wait: both 4-vertices would have ext_deg=2!
    // What if ONE 4-vertex has two (4,3,4,3,3)-faces adjacent to it, or what about a 5-vertex with TWO (5,3^4)-faces + ...?

    // 5. (4,3,3,3,3)-5-face sharing (4,3)-edge with (4,3,3,3,3,3)-6-face? No, 4-vertex has deg 3 -> ext_deg=1!
    // Let's test: (4,3,3,3,3)-5-face sharing (4,3)-edge with a (4,3,3,3,3,3)-6-face!
    // F1: 0(4)-1-2-3-4-0, F2: 0(4)-4-5-6-7-8-0 (6-face!)
    test_cfg("(4,3^4)-5-face adj (4,3^5)-6-face sharing (4,3)-edge", 9,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{4,5},{5,6},{6,7},{7,8},{8,0}},
        {4,3,3,3,3,3,3,3,3},
        {0,1,2,3,5,6,7,8});

    return 0;
}
