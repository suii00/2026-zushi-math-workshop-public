// test_lemma3c.cpp
// Verifies Lemma 3C (Star-Separated Cut with Post-F+ Escape Edges E2++):
//   E(G1), E2^0 in (0,1)  <  F in (2,3)  <  E2++ in (3,4)
// Tests D4c and Sea 2 (the last 2 UNSAT 1-islands from Waves 1-5!),
// with adversarial brute-force verification against random maximal good G1.

#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <queue>
#include <tuple>
#include <random>
#include <cassert>

using namespace std;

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

// Check Lemma 3C conditions for a split of order into:
//   E2^0 = order[0 .. split-1], E2++ = order[split .. m-1]
// Also checks if there exists a valid intra-block ordering of F (for each block B_a,
// order the vertices of B_a in F so Condition (3) holds).
static bool check_l3c_split(
    int n, const vector<pair<int,int>>& edges, const vector<int>& order, int split,
    uint32_t W_mask, const vector<uint32_t>& blocks,
    vector<vector<int>>& out_block_f_orders
) {
    int m = (int)order.size();
    // 1. Check full order is good and get R_full and R_0
    uint32_t R0[32], Rfull[32], Rpp[32];
    for (int i = 0; i < n; ++i) R0[i] = (1u << i);
    for (int idx = 0; idx < split; ++idx) {
        int a = edges[order[idx]].first, b = edges[order[idx]].second;
        for (int u = 0; u < n; ++u) if (((R0[u] >> a) & 1) && ((R0[u] >> b) & 1)) return false;
        for (int u = 0; u < n; ++u) {
            if ((R0[u] >> a) & 1) R0[u] |= (1u << b);
            else if ((R0[u] >> b) & 1) R0[u] |= (1u << a);
        }
    }
    for (int i = 0; i < n; ++i) Rfull[i] = R0[i];
    for (int idx = split; idx < m; ++idx) {
        int a = edges[order[idx]].first, b = edges[order[idx]].second;
        for (int u = 0; u < n; ++u) if (((Rfull[u] >> a) & 1) && ((Rfull[u] >> b) & 1)) return false;
        for (int u = 0; u < n; ++u) {
            if ((Rfull[u] >> a) & 1) Rfull[u] |= (1u << b);
            else if ((Rfull[u] >> b) & 1) Rfull[u] |= (1u << a);
        }
    }
    // Compute Rpp (reachability in E2++ alone)
    for (int i = 0; i < n; ++i) Rpp[i] = (1u << i);
    for (int idx = split; idx < m; ++idx) {
        int a = edges[order[idx]].first, b = edges[order[idx]].second;
        for (int u = 0; u < n; ++u) {
            if ((Rpp[u] >> a) & 1) Rpp[u] |= (1u << b);
            else if ((Rpp[u] >> b) & 1) Rpp[u] |= (1u << a);
        }
    }

    // Condition (1): Every v in V2 is reachable in E2++ from at most ONE w in W
    for (int v = 0; v < n; ++v) {
        int cnt = 0;
        for (uint32_t t = W_mask; t; t &= t - 1) {
            int w = __builtin_ctz(t);
            if ((Rpp[w] >> v) & 1) {
                if (++cnt >= 2) return false;
            }
        }
    }

    // Condition (2): For each block B_a and each u in V2, u reaches at most one w in B_a in E2^0
    for (uint32_t bm : blocks) {
        for (int u = 0; u < n; ++u) {
            if (__builtin_popcount(R0[u] & bm) >= 2) return false;
        }
    }

    // Condition (3): For each block B_a, can we order B_a (in F) such that
    // whenever w1 precedes w2 in B_a, there is NO (u, v) with u->w1 in E2^0, w2->v in E2++, and u->v in Rfull?
    // Equivalently, build the "must NOT precede" directed graph on B_a (w1 -> w2 forbidden => w2 must precede w1),
    // and check if it is a DAG (topological sort)!
    out_block_f_orders.clear();
    for (uint32_t bm : blocks) {
        vector<int> vs;
        for (int v = 0; v < n; ++v) if ((bm >> v) & 1) vs.push_back(v);
        int k = (int)vs.size();
        // must_before[i][j] = true means vs[i] MUST have smaller phi_F than vs[j]
        vector<vector<bool>> must_before(k, vector<bool>(k, false));
        for (int i = 0; i < k; ++i) {
            int w1 = vs[i];
            for (int j = 0; j < k; ++j) {
                if (i == j) continue;
                int w2 = vs[j];
                // Check if w1 < w2 is forbidden
                bool forb = false;
                for (int u = 0; u < n && !forb; ++u) {
                    if (!((R0[u] >> w1) & 1)) continue;
                    // u reaches w1 in E2^0. Does u reach any v in Rpp[w2] in Rfull?
                    if (Rfull[u] & Rpp[w2]) forb = true;
                }
                if (forb) must_before[j][i] = true; // w2 must come BEFORE w1
            }
        }
        // Topological sort of must_before
        vector<int> indeg(k, 0);
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < k; ++j)
                if (must_before[i][j]) indeg[j]++;
        queue<int> q;
        for (int i = 0; i < k; ++i) if (indeg[i] == 0) q.push(i);
        vector<int> ord;
        while (!q.empty()) {
            int x = q.front(); q.pop();
            ord.push_back(vs[x]);
            for (int y = 0; y < k; ++y)
                if (must_before[x][y] && --indeg[y] == 0) q.push(y);
        }
        if ((int)ord.size() < k) return false; // cycle in constraints!
        out_block_f_orders.push_back(ord);
    }
    return true;
}

static void adversarial_verify_l3c(
    int n2, const vector<pair<int,int>>& edges2, const vector<int>& order2, int split,
    const vector<int>& W, const vector<uint32_t>& blocks,
    const vector<vector<int>>& block_f_orders, int trials = 500
) {
    vector<int> ext_id(n2, -1);
    int next_ext = n2;
    for (uint32_t bm : blocks) {
        for (int v = 0; v < n2; ++v) if ((bm >> v) & 1) ext_id[v] = next_ext;
        next_ext++;
    }
    for (int w : W) if (ext_id[w] == -1) ext_id[w] = next_ext++;
    int n_tot = next_ext;
    assert(n_tot <= 32);

    vector<pair<int,int>> cand_g1;
    for (int i = n2; i < n_tot; ++i)
        for (int j = i + 1; j < n_tot; ++j)
            cand_g1.push_back({i, j});

    mt19937_64 rng(99999);
    for (int t = 0; t < trials; ++t) {
        shuffle(cand_g1.begin(), cand_g1.end(), rng);
        vector<pair<int,int>> g1_edges;
        uint32_t R1[32];
        for (int i = n2; i < n_tot; ++i) R1[i] = (1u << i);
        for (auto [u, v] : cand_g1) {
            bool ok = true;
            for (int x = n2; x < n_tot; ++x)
                if (((R1[x] >> u) & 1) && ((R1[x] >> v) & 1)) { ok = false; break; }
            if (ok) {
                g1_edges.push_back({u, v});
                for (int x = n2; x < n_tot; ++x) {
                    if ((R1[x] >> u) & 1) R1[x] |= (1u << v);
                    else if ((R1[x] >> v) & 1) R1[x] |= (1u << u);
                }
            }
        }
        // Build F respecting block_f_orders
        vector<pair<int,int>> f_edges;
        for (size_t bi = 0; bi < blocks.size(); ++bi) {
            for (int w : block_f_orders[bi]) f_edges.push_back({ext_id[w], w});
        }
        for (int w : W) {
            bool in_blk = false;
            for (uint32_t bm : blocks) if ((bm >> w) & 1) in_blk = true;
            if (!in_blk) f_edges.push_back({ext_id[w], w});
        }

        // Combined edge order: interleave G1 and E2^0, then F, then E2++
        vector<pair<int,int>> all_edges;
        size_t i1 = 0; int i2 = 0;
        while (i1 < g1_edges.size() || i2 < split) {
            if (i1 < g1_edges.size() && (i2 == split || (rng() & 1)))
                all_edges.push_back(g1_edges[i1++]);
            else
                all_edges.push_back(edges2[order2[i2++]]);
        }
        for (auto e : f_edges) all_edges.push_back(e);
        for (int idx = split; idx < (int)order2.size(); ++idx)
            all_edges.push_back(edges2[order2[idx]]);

        vector<int> id_order(all_edges.size());
        iota(id_order.begin(), id_order.end(), 0);
        if (!is_good_order(n_tot, all_edges, id_order)) {
            cerr << "FATAL: ADVERSARIAL VERIFICATION OF LEMMA 3C FAILED!\n";
            exit(1);
        }
    }
}

// Search for a Lemma 3C certificate with a single escape edge (or subset of escape edges incident to V2 \ W)
static void test_l3c_case(const string& name, int n, const vector<pair<int,int>>& edges,
                          const vector<int>& W, const vector<uint32_t>& blocks) {
    cout << "==========================================================\n";
    cout << "Testing Lemma 3C on: " << name << "\n";
    uint32_t W_mask = 0;
    for (int w : W) W_mask |= (1u << w);
    int m = (int)edges.size();

    // Try every single edge e_esc with at least one endpoint NOT in W as E2++ = {e_esc}
    // (For a single edge e_esc=(u,v) with u in W, v not in W, Condition (1) holds automatically!)
    mt19937_64 rng(42);
    for (int e_esc = 0; e_esc < m; ++e_esc) {
        int a = edges[e_esc].first, b = edges[e_esc].second;
        if (((W_mask >> a) & 1) && ((W_mask >> b) & 1)) continue; // both in W -> violates (1)

        // Find an ordering of the remaining m-1 edges (E2^0) + e_esc at the end!
        vector<int> rem;
        for (int i = 0; i < m; ++i) if (i != e_esc) rem.push_back(i);

        // Quick randomized search / SA over rem (m <= 10, so tiny!)
        for (int trial = 0; trial < 20000; ++trial) {
            shuffle(rem.begin(), rem.end(), rng);
            vector<int> ord = rem;
            ord.push_back(e_esc);
            vector<vector<int>> f_ords;
            if (check_l3c_split(n, edges, ord, m - 1, W_mask, blocks, f_ords)) {
                cout << "  >>> KILLED BY LEMMA 3C! <<<\n";
                cout << "  Escape edge E2++ = {(" << a << "," << b << ")}\n";
                cout << "  E2^0 order:";
                for (int i = 0; i < m - 1; ++i)
                    cout << " (" << edges[ord[i]].first << "," << edges[ord[i]].second << ")";
                cout << "\n";
                cout << "  Intra-block F orders:";
                for (const auto& fo : f_ords) {
                    cout << " [";
                    for (size_t i = 0; i < fo.size(); ++i) cout << (i ? " < " : "") << fo[i];
                    cout << "]";
                }
                cout << "\n";
                adversarial_verify_l3c(n, edges, ord, m - 1, W, blocks, f_ords, 500);
                cout << "  [Adversarial brute-force verification: PASSED 500/500!]\n";
                return;
            }
        }
    }
    cout << "  No single-edge Lemma 3C certificate found.\n";
}

int main() {
    // 1. D4c: (4,2,4,3,3) + extra deg2 at both 4v, UNSAT partition {0,6}, {2,5}
    test_l3c_case("D4c UNSAT partition {0,6}, {2,5}", 7,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{2,6}},
        {0, 2, 3, 4, 5, 6},
        {(1u<<0)|(1u<<6), (1u<<2)|(1u<<5)});

    // 2. Sea 2: (4,3^4) adj (4,3^5)-6-face, UNSAT partition {0,6}, {1,5}
    test_l3c_case("Sea 2 UNSAT partition {0,6}, {1,5}", 9,
        {{0,1},{1,2},{2,3},{3,4},{4,0},{4,5},{5,6},{6,7},{7,8},{8,0}},
        {0, 1, 2, 3, 5, 6, 7, 8},
        {(1u<<0)|(1u<<6), (1u<<1)|(1u<<5)});

    return 0;
}
