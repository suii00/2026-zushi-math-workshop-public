#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <cstring>
#include <queue>
#include <chrono>

using namespace std;

struct GraphConfig {
    string name;
    int n;
    vector<pair<int,int>> edges;
    vector<int> ext_deg;       // max number of external edges (chords or edges to V1) per vertex
    vector<int> outer_order;   // cyclic order of vertices on outer face that have ext_deg > 0
};

// Compute all-pairs shortest path distances in graph (n, edges)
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

// Generate all valid chord sets on outer_order vertices (girth >= 5, non-crossing, respecting ext_deg)
// A chord between outer_order[i] and outer_order[j] (i < j) is allowed if:
// - neither endpoint has used up its ext_deg
// - they are not already adjacent, and current dist >= 4 (so adding chord keeps girth >= 5)
// - does not cross previously added chords
void gen_chord_sets(
    int n,
    const vector<pair<int,int>>& base_edges,
    const vector<int>& base_ext_deg,
    const vector<int>& outer_order,
    int start_idx,
    vector<pair<int,int>>& cur_chords_idx, // indices into outer_order
    vector<int>& cur_ext_deg,
    vector<pair<int,int>>& cur_edges,
    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>>& results // (all_edges, remaining_ext_deg, chords_idx)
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
            if (dist[u][v] < 4) continue; // would create cycle of length <= 4

            // Check non-crossing with existing chords in cur_chords_idx
            bool crosses = false;
            for (auto [a, b] : cur_chords_idx) {
                // a < b and i < j
                if ((a < i && i < b && b < j) || (i < a && a < j && j < b)) {
                    crosses = true;
                    break;
                }
            }
            if (crosses) continue;

            // Add chord
            cur_chords_idx.push_back({i, j});
            cur_ext_deg[u]--;
            cur_ext_deg[v]--;
            cur_edges.push_back({u, v});
            gen_chord_sets(n, base_edges, base_ext_deg, outer_order, i, cur_chords_idx, cur_ext_deg, cur_edges, results);
            cur_edges.pop_back();
            cur_ext_deg[u]++;
            cur_ext_deg[v]++;
            cur_chords_idx.pop_back();
        }
    }
}

// Generate all non-crossing partitions of W (in cyclic order) where every two vertices in the same block
// have dist[w1][w2] >= 3.
// We represent a partition as a list of blocks (each block is a bitmask of vertex IDs, only keeping blocks of size >= 2).
struct Partition {
    vector<uint32_t> blocks; // only blocks with popcount >= 2
};

// Standard recursive generation of non-crossing partitions of elements 0..m-1
// To ensure non-crossing: when we assign element idx to an existing block b,
// no element between the last member of b and idx can belong to a block that started BEFORE b's last member.
// Equivalently, active blocks form a stack!
// Let's do standard stack-based non-crossing partition generation:
// Actually, simpler: maintain block_id[0..idx-1]. Two blocks A, B cross iff there exist a1 < b1 < a2 < b2
// with a1, a2 in A and b1, b2 in B.
void gen_nc_partitions(
    const vector<int>& W,
    const vector<int>& W_outer_pos,
    const vector<pair<int,int>>& chords_idx,
    const vector<vector<int>>& dist,
    int idx,
    vector<vector<int>>& blocks_pos, // positions in W for each block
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

    // Option 1: start a new block
    blocks_pos.push_back({idx});
    gen_nc_partitions(W, W_outer_pos, chords_idx, dist, idx + 1, blocks_pos, out);
    blocks_pos.pop_back();

    // Option 2: join an existing block b
    for (int b = 0; b < (int)blocks_pos.size(); ++b) {
        // Check dist >= 3 to all current members of block b
        bool dist_ok = true;
        for (int pos : blocks_pos[b]) {
            if (dist[W[pos]][v] < 3) {
                dist_ok = false;
                break;
            }
        }
        if (!dist_ok) continue;

        // Check planar separation by chords: v_opos and last_b's outer_pos must lie on the same side of every chord (a, b)
        int last_b = blocks_pos[b].back();
        int u_opos = W_outer_pos[last_b];
        bool crosses_chord = false;
        for (auto [ca, cb] : chords_idx) {
            // ca < cb in outer_order. Strict interior is (ca, cb).
            bool u_in = (ca < u_opos && u_opos < cb);
            bool v_in = (ca < v_opos && v_opos < cb);
            if (u_in != v_in) {
                crosses_chord = true;
                break;
            }
        }
        if (crosses_chord) continue;

        // Check non-crossing with other blocks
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

// Fast exact Lemma 3 solver for a given (n, edges, blocks)
struct Lemma3Solver {
    int n, m;
    vector<pair<int,int>> edges;
    vector<uint32_t> blocks; // collision blocks (each has >= 2 bits)
    vector<uint32_t> v_block_other; // for each vertex v, mask of OTHER vertices in v's collision block (0 if none)
    vector<uint32_t> edge_adj_mask; // bitmask of edges sharing a vertex with edge e (if m <= 32)
    vector<int> sol_order;
    long long nodes_visited;
    long long max_nodes;
    bool timed_out;

    bool init_and_solve(int _n, const vector<pair<int,int>>& _edges, const vector<uint32_t>& _blocks, long long _max_nodes = 5000000) {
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

        // Forward-checking: every unused edge MUST still be placeable!
        // Also collect candidate edges; maybe pick best ordering?
        // Wait: canonical commutation requires trying edges in any order, as long as we enforce:
        // if edge e is disjoint from prev_e, then e > prev_e.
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
                if ((ru & ab) == ab) return false; // can never place e!
                if (((ru >> a) & 1) && (ru & ob)) return false; // placing e would let u reach b and another in b's block
                if (((ru >> b) & 1) && (ru & oa)) return false;
            }
        }

        uint32_t prev_adj = (prev_e >= 0) ? edge_adj_mask[prev_e] : 0u;
        for (uint32_t tmp = unused; tmp; tmp &= tmp - 1) {
            int e = __builtin_ctz(tmp);
            // Canonical commutation pruning: if e is disjoint from prev_e and e < prev_e, skip!
            if (prev_e >= 0 && e < prev_e && !((prev_adj >> e) & 1)) continue;

            int a = edges[e].first;
            int b = edges[e].second;
            uint32_t newR[32];
            bool ok = true;
            uint32_t oa = v_block_other[a];
            uint32_t ob = v_block_other[b];
            for (int u = 0; u < n; ++u) {
                uint32_t ru = R[u];
                if ((ru >> a) & 1) {
                    // u will reach b (already checked b not in ru and ob not in ru)
                    ru |= (1u << b);
                } else if ((ru >> b) & 1) {
                    ru |= (1u << a);
                }
                newR[u] = ru;
            }
            // Note: we already checked in forward-checking that placing e doesn't violate GEL or Condition 3!
            sol_order[depth] = e;
            if (dfs(depth + 1, used_mask | (1u << e), e, newR)) return true;
            if (timed_out) return false;
        }
        return false;
    }
};

// Check if partition P1 is a refinement of P2 (i.e., every block of P1 is a subset of some block of P2)
bool is_refinement(const Partition& p1, const Partition& p2) {
    for (uint32_t b1 : p1.blocks) {
        bool found = false;
        for (uint32_t b2 : p2.blocks) {
            if ((b1 & b2) == b1) {
                found = true;
                break;
            }
        }
        if (!found) return false;
    }
    return true;
}

void test_config(const GraphConfig& cfg, bool verbose = false) {
    cout << "==========================================================\n";
    cout << "Testing: " << cfg.name << " (n=" << cfg.n << ", m_base=" << cfg.edges.size() << ")\n";

    // Verify all vertices have ext_deg <= 1 (or warn if > 1)
    int max_ext = 0;
    for (int d : cfg.ext_deg) max_ext = max(max_ext, d);
    if (max_ext > 1) {
        cout << "  WARNING: some vertex has ext_deg = " << max_ext << " > 1! Lemma 3 requires deg_{V1} <= 1.\n";
    }

    // Generate all chord sets
    vector<pair<int,int>> cur_chords_idx;
    vector<int> cur_ext = cfg.ext_deg;
    vector<pair<int,int>> cur_edges = cfg.edges;
    vector<tuple<vector<pair<int,int>>, vector<int>, vector<pair<int,int>>>> chord_configs;
    gen_chord_sets(cfg.n, cfg.edges, cfg.ext_deg, cfg.outer_order, 0, cur_chords_idx, cur_ext, cur_edges, chord_configs);
    cout << "  Total girth-5 planar chord configurations: " << chord_configs.size() << "\n";

    int total_cases = 0;
    int total_maximal_cases = 0;
    int sat_cases = 0;
    int unsat_cases = 0;
    int timeout_cases = 0;

    for (size_t ci = 0; ci < chord_configs.size(); ++ci) {
        const auto& [edges, rem_ext, chords_idx] = chord_configs[ci];

        // Remaining W in cyclic order
        vector<int> W, W_outer_pos;
        for (int opos = 0; opos < (int)cfg.outer_order.size(); ++opos) {
            int v = cfg.outer_order[opos];
            if (rem_ext[v] > 0) {
                W.push_back(v);
                W_outer_pos.push_back(opos);
            }
        }
        auto dist = all_pairs_dist(cfg.n, edges);

        vector<Partition> parts;
        vector<vector<int>> blocks_pos;
        gen_nc_partitions(W, W_outer_pos, chords_idx, dist, 0, blocks_pos, parts);
        total_cases += (int)parts.size();

        // Filter to maximal (coarsest) partitions! If all maximal partitions are SAT, ALL partitions are SAT!
        vector<Partition> max_parts;
        for (size_t i = 0; i < parts.size(); ++i) {
            bool dominated = false;
            for (size_t j = 0; j < parts.size(); ++j) {
                if (i == j) continue;
                if (is_refinement(parts[i], parts[j])) {
                    // Check if equal
                    if (is_refinement(parts[j], parts[i])) {
                        if (j < i) { dominated = true; break; }
                    } else {
                        dominated = true;
                        break;
                    }
                }
            }
            if (!dominated) max_parts.push_back(parts[i]);
        }
        total_maximal_cases += (int)max_parts.size();

        for (size_t pi = 0; pi < max_parts.size(); ++pi) {
            Lemma3Solver solver;
            bool ok = solver.init_and_solve(cfg.n, edges, max_parts[pi].blocks, 2000000);
            if (ok) {
                sat_cases++;
            } else if (solver.timed_out) {
                timeout_cases++;
                if (verbose || timeout_cases <= 3) {
                    cout << "  [TIMEOUT] chord_cfg #" << ci << " (+" << (edges.size() - cfg.edges.size()) << " chords), part #" << pi << " blocks:";
                    for (uint32_t bm : max_parts[pi].blocks) {
                        cout << " {";
                        for (int v = 0; v < cfg.n; ++v) if ((bm >> v) & 1) cout << v << ",";
                        cout << "}";
                    }
                    cout << "\n";
                }
            } else {
                unsat_cases++;
                if (verbose || unsat_cases <= 5) {
                    cout << "  [UNSAT] chord_cfg #" << ci << " (+" << (edges.size() - cfg.edges.size()) << " chords";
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

    cout << "  SUMMARY: total_partitions=" << total_cases
         << ", maximal=" << total_maximal_cases
         << ", SAT=" << sat_cases
         << ", UNSAT=" << unsat_cases
         << ", TIMEOUT=" << timeout_cases << "\n";
    if (unsat_cases == 0 && timeout_cases == 0 && max_ext <= 1) {
        cout << "  >>> VERDICT: 100% REDUCIBLE BY LEMMA 3! <<<\n";
    } else if (unsat_cases > 0) {
        cout << "  >>> VERDICT: OBSTRUCTION FOUND (NOT universally Lemma-3 reducible) <<<\n";
    } else {
        cout << "  >>> VERDICT: INCONCLUSIVE (timeouts or ext_deg > 1) <<<\n";
    }
}

int main() {
    // 1. Verify (R7): Two adjacent (4,3,3,3,3)-5-faces sharing a (4,3)-edge
    // Vertices:
    // 0: 4-vertex (deg 4 in G, deg 3 in H -> ext_deg 1)
    // 1: 3-vertex (shared with 0, deg 3 in G, deg 3 in H -> ext_deg 0)
    // Face 1: 0 - 2 - 3 - 4 - 1 - 0 (2,3,4 are 3-vertices -> ext_deg 1 each)
    // Face 2: 0 - 1 - 5 - 6 - 7 - 0 (5,6,7 are 3-vertices -> ext_deg 1 each)
    // Outer cycle order: 0, 2, 3, 4, 1(ext=0), 5, 6, 7
    {
        GraphConfig cfg;
        cfg.name = "(R7) Two adjacent (4,3,3,3,3)-5-faces sharing (4,3)-edge";
        cfg.n = 8;
        cfg.edges = {{0,1},{0,2},{2,3},{3,4},{4,1},{1,5},{5,6},{6,7},{7,0}};
        cfg.ext_deg = {1, 0, 1, 1, 1, 1, 1, 1};
        cfg.outer_order = {0, 2, 3, 4, 5, 6, 7};
        test_config(cfg);
    }

    // 2. Bottleneck 1a: 3 consecutive (5,3,3,3,3)-5-faces around a 5-vertex
    // 0: 5-vertex (deg 5 in G, deg 4 in H -> ext_deg 1)
    // Spokes from 0: 1, 2, 3, 4 (where 2, 3 are internal 3-vertices: deg 3 in H -> ext_deg 0;
    //                            1, 4 are boundary 3-vertices: deg 2 in H -> ext_deg 1)
    // Face 1: 0 - 1 - 5 - 6 - 2 - 0
    // Face 2: 0 - 2 - 7 - 8 - 3 - 0
    // Face 3: 0 - 3 - 9 - 10 - 4 - 0
    // Outer order: 0, 1, 5, 6, 7, 8, 9, 10, 4 (note 2, 3 have ext_deg 0)
    {
        GraphConfig cfg;
        cfg.name = "Bottleneck 1a: 3 consecutive (5,3,3,3,3)-5-faces around 5-vertex";
        cfg.n = 11;
        cfg.edges = {
            {0,1},{0,2},{0,3},{0,4},
            {1,5},{5,6},{6,2},
            {2,7},{7,8},{8,3},
            {3,9},{9,10},{10,4}
        };
        cfg.ext_deg = {1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1};
        cfg.outer_order = {0, 1, 5, 6, 7, 8, 9, 10, 4};
        test_config(cfg);
    }

    // Skip 1b and 1c since 1a already subsumes them!

    // 5. Bottleneck 2a: (4,3,3,3,3)-5-face adjacent to (4,4,3,3,3)-5-face sharing (4,3)-edge
    // Wait: in the (4,4,3,3,3)-face, the second 4-vertex has deg 4 in G, deg 2 in H -> ext_deg 2!
    // So we CANNOT put the second 4-vertex in V2!
    // Instead, V2 = the 7 vertices EXCLUDING the second 4-vertex!
    // Let's check:
    // 0: first 4-vertex (deg 4 in G, deg 3 in H -> ext_deg 1)
    // 1: shared 3-vertex (deg 3 in G, deg 3 in H -> ext_deg 0)
    // Face 1: 0 - 2 - 3 - 4 - 1 - 0 (all 3-vertices -> ext_deg 1 each)
    // Face 2: 0 - 1 - 5 - 6 - [x] - 0, where [x] is the second 4-vertex (in V1!).
    // Wait: if x is adjacent to 0, then 0 has neighbor x in V1, and 6 has neighbor x in V1!
    // Let's check the 2 placements of the second 4-vertex x on Face 2:
    //   Case 2a-i: x is adjacent to 0 (so Face 2 is 0 - 1 - 5 - 6 - x - 0).
    //     Then V2 = {0,1,2,3,4,5,6}, ALL have ext_deg <= 1! (And 0 and 6 are FORCED to share neighbor x in V1, which is a subset of all partitions!)
    //   Case 2a-ii: x is at distance 2 from 0 (so Face 2 is 0 - 1 - 5 - x - 6 - 0).
    //     Then V2 = {0,1,2,3,4,5,6}, ALL have ext_deg <= 1! (And 5 and 6 share neighbor x in V1!)
    {
        GraphConfig cfg;
        cfg.name = "Bottleneck 2a-i: (4,3,3,3,3) adj (4,4,3,3,3), 2nd 4-vtx adj to 0 (in V1)";
        cfg.n = 7;
        cfg.edges = {{0,1},{0,2},{2,3},{3,4},{4,1},{1,5},{5,6}};
        cfg.ext_deg = {1, 0, 1, 1, 1, 1, 1};
        cfg.outer_order = {0, 2, 3, 4, 5, 6};
        test_config(cfg);
    }
    {
        GraphConfig cfg;
        cfg.name = "Bottleneck 2a-ii: (4,3,3,3,3) adj (4,4,3,3,3), 2nd 4-vtx at dist 2 from 0 (in V1)";
        cfg.n = 7;
        cfg.edges = {{0,1},{0,2},{2,3},{3,4},{4,1},{1,5},{0,6}};
        cfg.ext_deg = {0, 0, 1, 1, 1, 1, 1};
        cfg.outer_order = {2, 3, 4, 5, 6};
        test_config(cfg);
    }

    // 6. Bottleneck 2b: 4-vertex with two opposite (4,3,3,3,3)-5-faces!
    // 0: 4-vertex (deg 4 in G, deg 4 in H -> ext_deg 0!)
    // Face 1: 0 - 1 - 2 - 3 - 4 - 0 (all 3-vertices -> ext_deg 1 each)
    // Face 2 (opposite): 0 - 5 - 6 - 7 - 8 - 0 (all 3-vertices -> ext_deg 1 each)
    // Outer order: 1, 2, 3, 4, 5, 6, 7, 8
    {
        GraphConfig cfg;
        cfg.name = "Bottleneck 2b: 4-vertex with two opposite (4,3,3,3,3)-5-faces";
        cfg.n = 9;
        cfg.edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {0,5},{5,6},{6,7},{7,8},{8,0}
        };
        cfg.ext_deg = {0, 1, 1, 1, 1, 1, 1, 1, 1};
        cfg.outer_order = {1, 2, 3, 4, 5, 6, 7, 8};
        test_config(cfg);
    }

    // 7. Bottleneck 3a: (d, 3, 2, 3, 3)-5-face (putting the 4 vertices {3,2,3,3} in V2, d in V1!)
    // Wait: if the 5-face is x - 0 - 1 - 2 - 3 - x where x is in V1, 1 is 2-vertex, 0,2,3 are 3-vertices:
    // 0 has ext_deg 2? NO! 0 is adjacent to x (in V1) AND has 1 more external edge (so ext_deg = 2)!
    // Wait: if 0 is a 3-vertex adjacent to x and 1, it has ONE more neighbor (total ext_deg = 2 -> cannot put 0 in V2 unless we include its other neighbor or x is in V2!).
    // What if x is a 4-vertex, and we test (4,2,3,3,3)-5-face with x NOT in V2? Still 0 has ext_deg 2!
    // What if we put 0,1,2,3,4 ALL in V2 for (4,2,3,3,3)?
    // Wait: 4-vertex has deg 2 in the 5-face -> ext_deg = 2!
    // Let's test TWO 5-faces sharing a (3,2,3)-path:
    // Path: 0(3) - 1(2) - 2(3).
    // Face 1: 0 - 1 - 2 - 3 - 4 - 0
    // Face 2: 0 - 1 - 2 - 5 - 6 - 0
    // Here 0 has deg 3 in H (ext_deg 0!), 1 has deg 2 in H (ext_deg 0!), 2 has deg 3 in H (ext_deg 0!).
    // If 3,4,5,6 are 3-vertices -> ext_deg 1 each!
    // What if 3 is a 4+-vertex (in V1)? Then 2 has ext_deg 1 (to 3), 4 has ext_deg 2 (to 3 and outside) -> exclude 3!
    // Let's test two (3,2,3,3,3) or (4+,3,2,3,3) sharing (3,2,3):
    // First: V2 = {0,1,2} (just the (3,2,3)-path, where 0,2 have ext_deg 2 -> not Lemma 3).
    // Second: V2 = {0,1,2,3,4,5,6} (two 5-faces sharing (3,2,3), all other vertices degree 3 -> ext_deg 1)
    {
        GraphConfig cfg;
        cfg.name = "Bottleneck 3a: Two (3,2,3,3,3)-5-faces sharing (3,2,3)-path";
        cfg.n = 7;
        cfg.edges = {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,0}};
        cfg.ext_deg = {0, 0, 0, 1, 1, 1, 1};
        cfg.outer_order = {3, 4, 6, 5};
        test_config(cfg);
    }

    // 8. Bottleneck 3b: Two 5-faces sharing (3,2,3)-path, where ONE vertex on each face is 4+ (in V1)!
    // Face 1: 0 - 1 - 2 - x1 - 4 - 0 (so 3 is x1 in V1; 4 is a 3-vertex -> ext_deg 2? Wait: 4 is adj to 0, x1, and one more -> ext_deg 2!)
    // So if 4 is NOT in V2 either, V2 = {0,1,2} has ext_deg 2 at 0 and 2!
    // Wait: what if x1 is at 3 (adj to 2) and 4 is ALSO 3-vertex, and we include 0,1,2,4,6? No, 4 has ext_deg 2.
    // What about a (4,2,3,3,3)-5-face where we include the 4-vertex AND its two other incident faces? Too big for now, let's check single (3,3,3,3,3)-5-face first as sanity check!
    {
        GraphConfig cfg;
        cfg.name = "Sanity check (R3): Single (3,3,3,3,3)-5-face";
        cfg.n = 5;
        cfg.edges = {{0,1},{1,2},{2,3},{3,4},{4,0}};
        cfg.ext_deg = {1, 1, 1, 1, 1};
        cfg.outer_order = {0, 1, 2, 3, 4};
        test_config(cfg);
    }

    return 0;
}
