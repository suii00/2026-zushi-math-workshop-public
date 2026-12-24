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

struct Lemma3Solver {
    int n, m;
    vector<pair<int,int>> edges;
    vector<uint32_t> blocks;
    vector<uint32_t> v_block_other;
    vector<uint32_t> edge_adj_mask;
    vector<int> sol_order;
    long long nodes_visited;
    long long max_nodes;
    bool timed_out;

    bool init_and_solve(int _n, const vector<pair<int,int>>& _edges, const vector<uint32_t>& _blocks, long long _max_nodes = 500000) {
        n = _n;
        edges = _edges;
        m = (int)edges.size();
        blocks = _blocks;
        v_block_other.assign(n, 0);
        for (uint32_t bm : blocks) {
            for (int v = 0; v < n; ++v) {
                if ((bm >> v) & 1) {
                    v_block_other[v] = bm ^ (1u << v);
                }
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
        sol_order.assign(m, -1);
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
        if (nodes_visited > max_nodes) {
            timed_out = true;
            return false;
        }

        uint32_t unused = ((1u << m) - 1u) ^ used_mask;
        for (uint32_t tmp = unused; tmp; tmp &= tmp - 1) {
            int e = __builtin_ctz(tmp);
            int a = edges[e].first;
            int b = edges[e].second;
            uint32_t ab = (1u << a) | (1u << b);
            uint32_t oa = v_block_other[a];
            uint32_t ob = v_block_other[b];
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

            int a = edges[e].first;
            int b = edges[e].second;
            uint32_t newR[32];
            for (int u = 0; u < n; ++u) {
                uint32_t ru = R[u];
                if ((ru >> a) & 1) ru |= (1u << b);
                else if ((ru >> b) & 1) ru |= (1u << a);
                newR[u] = ru;
            }
            sol_order[depth] = e;
            if (dfs(depth + 1, used_mask | (1u << e), e, newR)) return true;
            if (timed_out) return false;
        }
        return false;
    }
};

// Also check a FAST universal check: does ONE (or a few) fixed labelings of H12 cover most partitions?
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

bool find_order_sa(int n, const vector<pair<int,int>>& edges, const vector<uint32_t>& blocks, vector<int>& out_order, uint64_t seed = 42) {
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
    for (int r = 0; r < 20; ++r) {
        shuffle(perm.begin(), perm.end(), rng);
        int ce = eval(perm);
        if (ce == 0) { out_order = perm; return true; }
        for (int step = 0; step < 5000; ++step) {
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
    // H12: 12 vertices, 15 edges!
    // 0: x1, 1: x2 (central (3,3)-edge, ext_deg=0)
    // Outer 10-cycle in cyclic order:
    // 2: a1(d4), 3: z1(d3), 4: z2(d3), 5: a2(d4), 6: y1(d3), 7: b1(d4), 8: w1(d3), 9: w2(d3), 10: b2(d4), 11: y2(d3)
    // Edges:
    // Central: (0,1)
    // From x1(0): (0,2), (0,5)
    // From x2(1): (1,7), (1,10)
    // Outer 10-cycle: (2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,2)
    int n = 12;
    vector<pair<int,int>> base_edges = {
        {0,1}, {0,2}, {0,5}, {1,7}, {1,10},
        {2,3}, {3,4}, {4,5}, {5,6}, {6,7}, {7,8}, {8,9}, {9,10}, {10,11}, {11,2}
    };
    vector<int> base_ext_deg = {0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
    vector<int> outer_order = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11};

    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_sets;
    vector<pair<int,int>> cur_chords;
    vector<int> cur_ext = base_ext_deg;
    vector<pair<int,int>> cur_edges = base_edges;
    gen_chord_sets(n, outer_order, 0, cur_chords, cur_ext, cur_edges, chord_sets);

    cout << "H12: Generated " << chord_sets.size() << " planar girth>=5 chord sets.\n";

    long long total_cases = 0, sat_cases = 0, unsat_cases = 0, timeout_cases = 0;
    auto t0 = chrono::steady_clock::now();

    // Cache found solutions per chord set to speed up!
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
                if (find_order_sa(n, edges, p.blocks, sa_sol, 42 + total_cases) && check_order(n, edges, sa_sol, p.blocks)) {
                    ok = true;
                    cached_sols.push_back(sa_sol);
                } else {
                    Lemma3Solver solver;
                    ok = solver.init_and_solve(n, edges, p.blocks, 20000000);
                    if (ok) {
                        cached_sols.push_back(solver.sol_order);
                    } else if (solver.timed_out) {
                        timeout_cases++;
                        if (timeout_cases <= 10) {
                            cout << "  TIMEOUT on chord_set " << ci << " (chords=" << chords_idx.size() << ", blocks=" << p.blocks.size() << ")\n";
                        }
                        continue;
                    }
                }
            }
            if (ok) sat_cases++;
            else {
                unsat_cases++;
                if (unsat_cases <= 5) {
                    cout << "  UNSAT on chord_set " << ci << " (chords=" << chords_idx.size() << ", blocks=" << p.blocks.size() << ")\n";
                }
            }
        }
    }
    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "DONE in " << sec << " s!\n";
    cout << "Total cases=" << total_cases << " SAT=" << sat_cases
         << " UNSAT=" << unsat_cases << " TIMEOUT=" << timeout_cases << "\n";
    return 0;
}
