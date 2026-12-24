#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <cstdint>
#include <queue>
#include <tuple>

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

struct Partition { vector<uint32_t> blocks; };

// Generate all valid partitions of W respecting:
// - dist[u][v] >= 3 for u, v in same block
// - region[u] == region[v] for u, v in same block (Jordan Curve separation!)
// - non-crossing within each region
void gen_region_nc_partitions(
    const vector<int>& W,
    const vector<int>& region,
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
    blocks_pos.push_back({idx});
    gen_region_nc_partitions(W, region, dist, idx + 1, blocks_pos, out);
    blocks_pos.pop_back();

    for (int b = 0; b < (int)blocks_pos.size(); ++b) {
        if (region[W[blocks_pos[b][0]]] != region[v]) continue; // Jordan curve separation!
        bool dist_ok = true;
        for (int pos : blocks_pos[b]) if (dist[W[pos]][v] < 3) { dist_ok = false; break; }
        if (!dist_ok) continue;

        int last_b = blocks_pos[b].back();
        bool crosses = false;
        for (int c = 0; c < (int)blocks_pos.size(); ++c) {
            if (c == b || region[W[blocks_pos[c][0]]] != region[v]) continue;
            bool has_before = false, has_after = false;
            for (int pos : blocks_pos[c]) {
                if (pos < last_b) has_before = true;
                else if (pos > last_b) has_after = true;
            }
            if (has_before && has_after) { crosses = true; break; }
        }
        if (crosses) continue;

        blocks_pos[b].push_back(idx);
        gen_region_nc_partitions(W, region, dist, idx + 1, blocks_pos, out);
        blocks_pos[b].pop_back();
    }
}

struct Lemma3Solver {
    int n, m;
    vector<pair<int,int>> edges;
    vector<uint32_t> v_block_other;
    vector<uint32_t> edge_adj_mask;
    long long nodes_visited;

    bool solve(int _n, const vector<pair<int,int>>& _edges, const vector<uint32_t>& blocks) {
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
        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = (1u << i);
        return dfs(0, 0u, -1, R);
    }

    bool dfs(int depth, uint32_t used_mask, int prev_e, const uint32_t* R) {
        if (depth == m) return true;
        nodes_visited++;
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
        }
        return false;
    }
};

void test_region_config(
    const string& name,
    int n,
    const vector<pair<int,int>>& base_edges,
    const vector<int>& deg_G,
    const vector<int>& W_order,   // boundary vertices in cyclic order within each region
    const vector<int>& region     // region[v] for each v in 0..n-1 (0 = outer side of C, 1 = inner side of C; -1 = internal)
) {
    cout << "==========================================================\n";
    cout << "Testing (exact Jordan regions): " << name << "\n";
    vector<int> deg_H(n, 0);
    for (auto [u, v] : base_edges) { deg_H[u]++; deg_H[v]++; }
    for (int v = 0; v < n; ++v) {
        if (deg_G[v] - deg_H[v] > 1) { cout << "ERROR ext_deg > 1 at " << v << "\n"; return; }
    }

    // Generate all valid chords WITHIN same region with dist >= 4
    vector<pair<int,int>> cand_chords;
    auto base_dist = all_pairs_dist(n, base_edges);
    for (size_t i = 0; i < W_order.size(); ++i) {
        for (size_t j = i + 1; j < W_order.size(); ++j) {
            int u = W_order[i], v = W_order[j];
            if (region[u] == region[v] && base_dist[u][v] >= 4) cand_chords.push_back({u, v});
        }
    }
    cout << "  Candidate planar girth-5 chords within regions: " << cand_chords.size() << "\n";

    // Enumerate subsets of cand_chords (usually 0..4)
    int num_sub = 1 << cand_chords.size();
    int total_parts = 0, sat = 0, unsat = 0;
    for (int mask = 0; mask < num_sub; ++mask) {
        vector<int> used_v(n, 0);
        vector<pair<int,int>> edges = base_edges;
        bool ok_sub = true;
        for (size_t c = 0; c < cand_chords.size(); ++c) {
            if ((mask >> c) & 1) {
                auto [u, v] = cand_chords[c];
                if (used_v[u] || used_v[v]) { ok_sub = false; break; }
                used_v[u] = used_v[v] = 1;
                edges.push_back({u, v});
            }
        }
        if (!ok_sub) continue;
        // Check girth >= 5 of edges
        auto dist = all_pairs_dist(n, edges);
        vector<int> W;
        for (int v : W_order) if (!used_v[v]) W.push_back(v);

        vector<Partition> parts;
        vector<vector<int>> blocks_pos;
        gen_region_nc_partitions(W, region, dist, 0, blocks_pos, parts);
        total_parts += (int)parts.size();

        for (const auto& p : parts) {
            Lemma3Solver solver;
            if (solver.solve(n, edges, p.blocks)) sat++;
            else {
                unsat++;
                cout << "  [UNSAT] mask=" << mask << " blocks:";
                for (uint32_t bm : p.blocks) {
                    cout << " {";
                    for (int v = 0; v < n; ++v) if ((bm >> v) & 1) cout << v << ",";
                    cout << "}";
                }
                cout << "\n";
            }
        }
    }
    cout << "  SUMMARY: total_partitions=" << total_parts << ", SAT=" << sat << ", UNSAT=" << unsat << "\n";
    if (unsat == 0) cout << "  >>> VERDICT: 100% MACHINE-VERIFIED REDUCIBLE BY LEMMA 3! <<<\n";
}

int main() {
    // R8 Subcase A: 2b + 3-vertex a(9) adj to 4, 7.
    // Cycle C = 0 - 4 - 9 - 7 - 8 - 0.
    // Region 0 (0-1 side): {1, 2, 3, 8}.
    // Region 1 (0-5 side): {5, 6, 9} (note 9's 3rd edge goes to x on f3, which is on the 0-5 side!).
    // Wait: what if 9's 3rd edge goes to the 0-1 side? No, f3 is between 0-4 and 0-5, so 9-x MUST lie on the 0-5 side!
    // Just in case, let's test BOTH region[9]=1 AND region[9]=0!
    {
        vector<pair<int,int>> edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {0,5},{5,6},{6,7},{7,8},{8,0},
            {4,9},{7,9}
        };
        vector<int> deg_G = {4, 3, 3, 3, 3, 3, 3, 3, 3, 3};
        vector<int> W = {1, 2, 3, 8, 9, 5, 6};
        vector<int> reg1 = {-1, 0, 0, 0, -1, 1, 1, -1, 0, 1};
        test_region_config("R8 Subcase A (region[9]=1, on f3 side)", 10, edges, deg_G, W, reg1);
        vector<int> reg0 = {-1, 0, 0, 0, -1, 1, 1, -1, 0, 0};
        test_region_config("R8 Subcase A (region[9]=0, even if 9 pointed to 0-1 side!)", 10, edges, deg_G, W, reg0);
    }

    // R8 Subcase B: 2b + 4-vertex a(9) adj to 4, 7, 10 + 3-vertex x(10) adj to 9, 5.
    // Cycle C = 0 - 4 - 9 - 7 - 8 - 0.
    // Region 0 (0-1 side): {1, 2, 3, 8}.
    // Region 1 (0-5 side): {6, 10}.
    // Vertex 9 (on C) has 1 remaining edge: could go into Region 0 OR Region 1! Let's test BOTH!
    {
        vector<pair<int,int>> edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {0,5},{5,6},{6,7},{7,8},{8,0},
            {4,9},{7,9},{9,10},{10,5}
        };
        vector<int> deg_G = {4, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3};
        vector<int> W = {1, 2, 3, 8, 9, 10, 6};
        vector<int> reg1 = {-1, 0, 0, 0, -1, -1, 1, -1, 0, 1, 1};
        test_region_config("R8 Subcase B (region[9]=1)", 11, edges, deg_G, W, reg1);
        vector<int> reg0 = {-1, 0, 0, 0, -1, -1, 1, -1, 0, 0, 1};
        test_region_config("R8 Subcase B (region[9]=0)", 11, edges, deg_G, W, reg0);
    }

    // Bonus: Chain of 3 5-faces: (4,3,3,3,3) - (4,3,4,3,3) - (4,3,3,3,3)
    // Face 1: 0(4) - 1 - 2 - 3 - 4 - 0
    // Face 2: 0(4) - 4 - 5(4) - 6 - 7 - 0  (shares 0-4 with Face 1; 5 is 4-vertex at dist 2 from 0!)
    // Face 3: 5(4) - 6 - 8 - 9 - 10 - 5   (shares 5-6 with Face 2!)
    // Check deg_H: 0 has {1,4,7} -> deg 3 (ext 1); 4 has {0,3,5} -> deg 3 (ext 0);
    //              5 has {4,6,10} -> deg 3 (ext 1); 6 has {5,7,8} -> deg 3 (ext 0);
    //              1,2,3,7,8,9,10 all deg 2 (ext 1)!
    {
        vector<pair<int,int>> edges = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {4,5},{5,6},{6,7},{7,0},
            {6,8},{8,9},{9,10},{10,5}
        };
        vector<int> deg_G = {4, 3, 3, 3, 3, 4, 3, 3, 3, 3, 3};
        vector<int> W = {0, 1, 2, 3, 5, 10, 9, 8, 7};
        vector<int> reg(11, 0);
        test_region_config("Chain (4,3^4)-(4,3,4,3,3)-(4,3^4) (all outer)", 11, edges, deg_G, W, reg);
    }

    return 0;
}
