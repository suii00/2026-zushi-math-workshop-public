#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <cstdint>
#include <queue>
#include <tuple>

using namespace std;

struct GraphConfig {
    string name;
    int n;
    vector<pair<int,int>> edges;
    vector<int> deg_G;
    vector<int> outer_order;
};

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
            if (dist[W[pos]][v] < 3) { dist_ok = false; break; }
        }
        if (!dist_ok) continue;

        int last_b = blocks_pos[b].back();
        int u_opos = W_outer_pos[last_b];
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

struct Lemma3Solver {
    int n, m;
    vector<pair<int,int>> edges;
    vector<uint32_t> blocks;
    vector<uint32_t> v_block_other;
    vector<uint32_t> edge_adj_mask;
    long long nodes_visited;
    long long max_nodes;
    bool timed_out;

    bool init_and_solve(int _n, const vector<pair<int,int>>& _edges, const vector<uint32_t>& _blocks, long long _max_nodes = 3000000) {
        n = _n;
        edges = _edges;
        m = (int)edges.size();
        blocks = _blocks;
        v_block_other.assign(n, 0);
        for (uint32_t bm : blocks) {
            for (int v = 0; v < n; ++v) {
                if ((bm >> v) & 1) v_block_other[v] = bm ^ (1u << v);
            }
        }
        edge_adj_mask.assign(m, 0);
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < m; ++j) {
                if (i == j) continue;
                if (edges[i].first == edges[j].first || edges[i].first == edges[j].second ||
                    edges[i].second == edges[j].first || edges[i].second == edges[j].second) {
                    edge_adj_mask[i] |= (1u << j);
                }
            }
        }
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

bool is_refinement(const Partition& p1, const Partition& p2) {
    for (uint32_t b1 : p1.blocks) {
        bool found = false;
        for (uint32_t b2 : p2.blocks) {
            if ((b1 & b2) == b1) { found = true; break; }
        }
        if (!found) return false;
    }
    return true;
}

void test_config(const GraphConfig& cfg) {
    cout << "==========================================================\n";
    cout << "Testing: " << cfg.name << " (n=" << cfg.n << ", m_base=" << cfg.edges.size() << ")\n";
    vector<int> deg_H(cfg.n, 0);
    for (auto [u, v] : cfg.edges) { deg_H[u]++; deg_H[v]++; }
    vector<int> ext_deg(cfg.n, 0);
    int max_ext = 0;
    for (int v = 0; v < cfg.n; ++v) {
        ext_deg[v] = cfg.deg_G[v] - deg_H[v];
        max_ext = max(max_ext, ext_deg[v]);
    }
    if (max_ext > 1) {
        cout << "  ERROR: max ext_deg = " << max_ext << " > 1!\n";
        return;
    }
    vector<int> active_outer;
    for (int v : cfg.outer_order) if (ext_deg[v] > 0) active_outer.push_back(v);

    vector<pair<int,int>> cur_chords_idx;
    vector<int> cur_ext = ext_deg;
    vector<pair<int,int>> cur_edges = cfg.edges;
    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_configs;
    gen_chord_sets(cfg.n, active_outer, 0, cur_chords_idx, cur_ext, cur_edges, chord_configs);
    cout << "  Active boundary (" << active_outer.size() << "):";
    for (int v : active_outer) cout << " " << v;
    cout << " | Chord configs: " << chord_configs.size() << "\n";

    int total_cases = 0, total_maximal = 0, sat_cases = 0, unsat_cases = 0, timeout_cases = 0;
    for (size_t ci = 0; ci < chord_configs.size(); ++ci) {
        const auto& [edges, rem_ext, chords_idx] = chord_configs[ci];
        vector<int> W, W_outer_pos;
        for (int opos = 0; opos < (int)active_outer.size(); ++opos) {
            int v = active_outer[opos];
            if (rem_ext[v] > 0) { W.push_back(v); W_outer_pos.push_back(opos); }
        }
        auto dist = all_pairs_dist(cfg.n, edges);
        vector<Partition> parts;
        vector<vector<int>> blocks_pos;
        gen_nc_partitions(W, W_outer_pos, chords_idx, dist, 0, blocks_pos, parts);
        total_cases += (int)parts.size();

        vector<Partition> max_parts;
        for (size_t i = 0; i < parts.size(); ++i) {
            bool dominated = false;
            for (size_t j = 0; j < parts.size(); ++j) {
                if (i == j) continue;
                if (is_refinement(parts[i], parts[j])) {
                    if (is_refinement(parts[j], parts[i])) { if (j < i) { dominated = true; break; } }
                    else { dominated = true; break; }
                }
            }
            if (!dominated) max_parts.push_back(parts[i]);
        }
        total_maximal += (int)max_parts.size();

        for (size_t pi = 0; pi < max_parts.size(); ++pi) {
            Lemma3Solver solver;
            bool ok = solver.init_and_solve(cfg.n, edges, max_parts[pi].blocks, 3000000);
            if (ok) sat_cases++;
            else if (solver.timed_out) { timeout_cases++; cout << "  [TIMEOUT] ci=" << ci << "\n"; }
            else {
                unsat_cases++;
                if (unsat_cases <= 5) {
                    cout << "  [UNSAT] ci=" << ci << " (+" << (edges.size() - cfg.edges.size()) << " chords";
                    for (size_t e = cfg.edges.size(); e < edges.size(); ++e)
                        cout << " (" << edges[e].first << "," << edges[e].second << ")";
                    cout << "), blocks:";
                    for (uint32_t bm : max_parts[pi].blocks) {
                        cout << " {";
                        for (int v = 0; v < cfg.n; ++v) if ((bm >> v) & 1) cout << v << ",";
                        cout << "}";
                    }
                    cout << " (nodes=" << solver.nodes_visited << ")\n";
                }
            }
        }
    }
    cout << "  SUMMARY: total=" << total_cases << ", maximal=" << total_maximal
         << ", SAT=" << sat_cases << ", UNSAT=" << unsat_cases << ", TIMEOUT=" << timeout_cases << "\n";
    if (unsat_cases == 0 && timeout_cases == 0) cout << "  >>> VERDICT: 100% REDUCIBLE BY LEMMA 3! <<<\n";
    else cout << "  >>> VERDICT: OBSTRUCTION / TIMEOUT <<<\n";
}

int main() {
    // Config T4: Two adjacent (4,4,3,3,3)-5-faces sharing a (4,4)-edge!
    // 0, 1: 4-vertices (shared edge 0-1)
    // Face 1: 0 - 2 - 3 - 4 - 1 - 0
    // Face 2: 0 - 1 - 5 - 6 - 7 - 0
    // Outer order: 0, 2, 3, 4, 1, 5, 6, 7 (ALL have ext_deg = 1!)
    {
        GraphConfig cfg;
        cfg.name = "Config T4: Two adjacent (4,4,3,3,3)-5-faces sharing a (4,4)-edge";
        cfg.n = 8;
        cfg.edges = {{0,1},{0,2},{2,3},{3,4},{4,1},{1,5},{5,6},{6,7},{7,0}};
        cfg.deg_G = {4, 4, 3, 3, 3, 3, 3, 3};
        cfg.outer_order = {0, 2, 3, 4, 1, 5, 6, 7};
        test_config(cfg);
    }

    // Config T1: 4-vtx (0) with f1=(4,3,3,3,3), f2=(4,4,3,3,3), f3=(4,4,3,3,3) where p(2) is 4-vtx shared by f2,f3!
    // 0: 4-vtx (deg 4 in H: 1, 4, 2, 3 -> ext_deg 0!)
    // f1: 0 - 1 - 5 - 6 - 4 - 0 (all 3-vtx)
    // f2: 0 - 4 - 7 - 8 - 2 - 0 (4,7,8 are 3-vtx; 2 is 4-vtx!)
    // f3: 0 - 2 - 9 - 10 - 3 - 0 (9,10,3 are 3-vtx)
    // Outer order: 1, 5, 6, 7, 8, 2, 9, 10, 3 (note 0 and 4 have ext_deg 0!)
    {
        GraphConfig cfg;
        cfg.name = "Config T1: 4-vtx with f1=(4,3^4) + f2,f3=(4,4,3^3) sharing (4,4)-edge";
        cfg.n = 11;
        cfg.edges = {
            {0,1},{1,5},{5,6},{6,4},{4,0},
            {4,7},{7,8},{8,2},{2,0},
            {2,9},{9,10},{10,3},{3,0}
        };
        cfg.deg_G = {4, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3};
        cfg.outer_order = {1, 5, 6, 7, 8, 2, 9, 10, 3};
        test_config(cfg);
    }

    // Config T5: 5-vtx (0) with two consecutive (5,3,3,3,3)-5-faces + one (5,4,3,3,3)-5-face where the 4-vtx is adjacent to 0?
    // No, that 4-vtx would have ext_deg 2.
    // What about 5-vtx (0) with THREE consecutive faces: (5,3^4), (5,4,3^3) [with 4-vtx shared with next], (5,4,3^3)?
    // Wait: 0 has deg 4 in H -> ext_deg(0) = 1; shared 4-vtx has deg 3 in H -> ext_deg = 1!
    {
        GraphConfig cfg;
        cfg.name = "Config T5: 5-vtx with (5,3^4) + two (5,4,3^3) sharing (5,4)-edge";
        cfg.n = 11;
        cfg.edges = {
            {0,1},{0,2},{0,3},{0,4},
            {1,5},{5,6},{6,2},
            {2,7},{7,8},{8,3},
            {3,9},{9,10},{10,4}
        };
        cfg.deg_G = {5, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3}; // vertex 3 is the 4-vertex!
        cfg.outer_order = {0, 1, 5, 6, 7, 8, 3, 9, 10, 4};
        test_config(cfg);
    }

    return 0;
}
