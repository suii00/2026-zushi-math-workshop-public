// p14d3_gap24_4e_sep.cpp
// SA solver for the 8 failing partitions of 4e-sub1 under 5-band Edge-Split (F1^- < H^- < E(G1) < H^+ < F1^+)
// with planar R1 / R2 / R3 separation!
// Tests BOTH:
//   Mode 1: a and b CANNOT connect via R3 (R3 is a 6-face, or no G1 path between R1 and R2)
//   Mode 2: a and b CAN connect via R3 (a-x-b for Family A; direct (a,b) or a-x-b for Family B),
//           while R1\{a} and R2\{b} remain separated by {a, b}.

#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <random>
#include <functional>
#include <cstdint>
#include <cassert>

using namespace std;

static bool is_good_explicit(int n, const vector<pair<int,int>>& edges, const vector<int>& labels) {
    int m = (int)edges.size();
    vector<int> ord(m); iota(ord.begin(), ord.end(), 0);
    sort(ord.begin(), ord.end(), [&](int a, int b) { return labels[a] < labels[b]; });
    vector<uint64_t> R(n, 0);
    for (int i = 0; i < n; ++i) R[i] = (1ULL << i);
    for (int e : ord) {
        int a = edges[e].first, b = edges[e].second;
        for (int u = 0; u < n; ++u)
            if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) return false;
        for (int u = 0; u < n; ++u) {
            if ((R[u] >> a) & 1) R[u] |= (1ULL << b);
            else if ((R[u] >> b) & 1) R[u] |= (1ULL << a);
        }
    }
    return true;
}

struct CaseSpec {
    string name;
    vector<vector<int>> blocks;
    vector<int> r1_verts;
    vector<int> r2_verts;
    bool allow_ab_edge;
};

// Exact algebraic checker for 5-band separated G1:
// Any G1-segment inside comp1 = R1 (connecting x != y in outer_nodes(R1)),
// or inside comp2 = R2 (connecting x != y in outer_nodes(R2)),
// or inside comp3 = {node_a, node_b} (when mode==2, connecting node_a <-> node_b!).
// Wait: a simple cycle in G can enter/leave H U F1 at outer_nodes.
// Wait: inside comp1, any pair of distinct nodes can connect in G1; inside comp2, any pair of distinct nodes can connect in G1;
// and if mode==2, node_a and node_b can ALSO connect in G1!
// Notice that since node_a is in comp1 and comp3, and node_b is in comp2 and comp3,
// in G1 ANY two nodes x in comp1 and y in comp2 can ONLY connect through node_a -> node_b (using comp3)!
// Even simpler: just test against 20 random G1 graphs inside SA, or compute exact segment penalty!
// Let's compute exact simple-path segment penalties + verify against 500 random G1 trials!
struct SepPenalty {
    int nH;
    vector<pair<int,int>> edgesH;
    vector<int> W;
    vector<int> outer_of;
    int node_a, node_b;
    vector<int> comp_id_of_outer; // bitmask of comps (bit 0=comp1, bit 1=comp2, bit 2=comp3)
    struct PathRec { int u, v; vector<int> eidx; };
    vector<PathRec> all_w_paths;
    vector<vector<int>> all_cycles;

    void init(int _nH, const vector<pair<int,int>>& _edgesH, const vector<int>& _W,
              const CaseSpec& spec, bool allow_r3_conn) {
        nH = _nH; edgesH = _edgesH; W = _W;
        outer_of.assign(nH, -1);
        int nb = 0;
        for (const auto& blk : spec.blocks) {
            for (int v : blk) outer_of[v] = nH + nb;
            nb++;
        }
        for (int w : W) if (outer_of[w] == -1) outer_of[w] = nH + (nb++);
        node_a = outer_of[spec.blocks[0][0]];
        node_b = outer_of[spec.blocks[1][0]];

        comp_id_of_outer.assign(nH + nb, 0);
        comp_id_of_outer[node_a] |= 1;
        for (int v : spec.r1_verts) comp_id_of_outer[outer_of[v]] |= 1;
        comp_id_of_outer[node_b] |= 2;
        for (int v : spec.r2_verts) comp_id_of_outer[outer_of[v]] |= 2;
        if (allow_r3_conn) {
            comp_id_of_outer[node_a] |= 4;
            comp_id_of_outer[node_b] |= 4;
        }

        int mH = (int)edgesH.size();
        vector<vector<pair<int,int>>> adj(nH);
        for (int i = 0; i < mH; ++i) {
            adj[edgesH[i].first].push_back({edgesH[i].second, i});
            adj[edgesH[i].second].push_back({edgesH[i].first, i});
        }
        uint32_t W_mask = 0;
        for (int w : W) W_mask |= (1u << w);

        vector<bool> vis(nH, false);
        vector<int> ce;
        function<void(int, int)> dfs = [&](int s, int u) {
            for (auto [v, ei] : adj[u]) {
                if (vis[v]) continue;
                ce.push_back(ei);
                if (((W_mask >> v) & 1) && v > s) {
                    all_w_paths.push_back({s, v, ce});
                }
                vis[v] = true; dfs(s, v); vis[v] = false;
                ce.pop_back();
            }
        };
        for (int w : W) { vis[w] = true; dfs(w, w); vis[w] = false; }
    }

    int eval(const vector<int>& ord, int k, uint32_t Wm, uint32_t Wp) const {
        int mH = (int)edgesH.size();
        vector<int> rank(mH);
        for (int r = 0; r < mH; ++r) rank[ord[r]] = r;
        uint32_t R[32];
        for (int i = 0; i < nH; ++i) R[i] = (1u << i);
        int pen = 0;
        for (int e : ord) {
            int a = edgesH[e].first, b = edgesH[e].second;
            for (int u = 0; u < nH; ++u) if (((R[u] >> a) & 1) && ((R[u] >> b) & 1)) pen += 10;
            for (int u = 0; u < nH; ++u) {
                if ((R[u] >> a) & 1) R[u] |= (1u << b);
                else if ((R[u] >> b) & 1) R[u] |= (1u << a);
            }
        }
        // Check if two outer nodes x, y can connect in G1:
        // Wait: if comp3 connects node_a and node_b, then comp1 and comp2 are ALSO connected via node_a--node_b!
        // Wait: in R1/R2/R3, ANY path in G1 between comp1 and comp2 MUST pass through node_a and node_b!
        // Specifically, in G1, the edge/path between u in R1 and v in R2 is: u -...-> node_a ->...-> node_b ->...-> v.
        // In a 5-band labeling where F1^- < H^- < E(G1) < H^+ < F1^+, ANY G1-path between two outer nodes ox != oy
        // ONLY fails to have an interior local min if ox == oy (same block) OR it connects two distinct outer nodes in the same G1-component!
        // Wait: if ox != oy are in the same G1-component, an arbitrary good G1-path between ox and oy can be monotone (0 local mins against W^- or W^+)!
        // Specifically, for ANY pair w1, w2 in W such that outer_of[w1] and outer_of[w2] can reach each other in G1:
        // (i.e. outer_of[w1] == outer_of[w2], OR (comp_id[ox] & comp_id[oy]) != 0, OR allow_r3_conn is true so ALL outer nodes are in one G1-component?!)
        // WAIT! If allow_r3_conn is true, node_a connects to node_b in G1, which connects comp1 to comp2 in G1!
        // EXCEPT in G1, any path from comp1 to comp2 goes through node_a and node_b (AND node_a has F1 edges to {1,5}, node_b has F1 edges to {3,12}, which are NOT in G1)!
        // For our penalty, simply penalize:
        //   - if w1 in W^- and w2 in W^+ and R[w1] has w2 -> +5 (forbidden if ox==oy or connected in G1)
        //   - for any w1, w2 in same block OR same comp_id: check path condition!
        for (int w1 : W) {
            if (!((Wm >> w1) & 1)) continue;
            for (int w2 : W) {
                if (!((Wp >> w2) & 1)) continue;
                if ((R[w1] >> w2) & 1) {
                    int ox = outer_of[w1], oy = outer_of[w2];
                    if (ox == oy || (comp_id_of_outer[ox] & comp_id_of_outer[oy]) != 0 || ((comp_id_of_outer[node_a] & 4) != 0)) {
                        pen += 5;
                    }
                }
            }
        }
        // Check all W-paths between w1, w2 in the SAME block (ox == oy):
        // (For ox != oy, G1 between ox and oy has values in [1000..1999];
        //  in W^+, F1^+ > H^+ > G1 gives >=1 local min in G1 and >=1 in H;
        //  W^- -> W^+ is already ruled out above!)
        for (const auto& P : all_w_paths) {
            int ox = outer_of[P.u], oy = outer_of[P.v];
            if (ox != oy) continue;
            int L = (int)P.eidx.size();
            bool u_m = (Wm >> P.u) & 1, v_m = (Wm >> P.v) & 1;
            if (u_m && v_m) {
                // Need interior local min in P (or rank < k? Wait: both end edges are in F1^- < H^-, so we need an interior local min!)
                bool ok = false;
                for (int i = 1; i <= L - 2; ++i)
                    if (rank[P.eidx[i]] < rank[P.eidx[i-1]] && rank[P.eidx[i]] < rank[P.eidx[i+1]]) { ok = true; break; }
                if (!ok) pen += 3;
            } else if (!u_m && !v_m) {
                int cnt = 0;
                for (int i = 0; i < L; ++i) {
                    bool lp = (i == 0) ? true : (rank[P.eidx[i]] < rank[P.eidx[i-1]]);
                    bool ln = (i == L - 1) ? true : (rank[P.eidx[i]] < rank[P.eidx[i+1]]);
                    if (lp && ln) cnt++;
                }
                if (cnt < 2) pen += 3;
            }
        }
        return pen;
    }
};

static bool check_5band_separated(
    int nH, const vector<pair<int,int>>& edgesH, const vector<int>& W,
    const vector<int>& ordH, int k, uint32_t Wm, uint32_t Wp,
    const CaseSpec& spec, bool allow_r3_conn, int trials, uint64_t seed
) {
    int mH = (int)edgesH.size();
    vector<int> rank(mH);
    for (int r = 0; r < mH; ++r) rank[ordH[r]] = r;

    vector<int> outer_of(nH, -1);
    int nb = 0;
    for (const auto& blk : spec.blocks) {
        for (int v : blk) outer_of[v] = nH + nb;
        nb++;
    }
    for (int w : W) if (outer_of[w] == -1) outer_of[w] = nH + (nb++);

    int node_a = outer_of[spec.blocks[0][0]];
    int node_b = outer_of[spec.blocks[1][0]];

    vector<int> comp1 = {node_a};
    for (int v : spec.r1_verts) {
        if (outer_of[v] != node_a && find(comp1.begin(), comp1.end(), outer_of[v]) == comp1.end())
            comp1.push_back(outer_of[v]);
    }
    vector<int> comp2 = {node_b};
    for (int v : spec.r2_verts) {
        if (outer_of[v] != node_b && find(comp2.begin(), comp2.end(), outer_of[v]) == comp2.end())
            comp2.push_back(outer_of[v]);
    }
    int ex0 = nH + nb, ex1 = nH + nb + 1, ex2 = nH + nb + 2, ex3 = nH + nb + 3;
    comp1.push_back(ex0);
    comp2.push_back(ex1);
    vector<int> comp3 = {node_a, node_b, ex2, ex3};
    int N_tot = nH + nb + 4;

    mt19937_64 rng(seed);
    for (int tr = 0; tr < trials; ++tr) {
        vector<pair<int,int>> fe = edgesH;
        vector<int> fl(mH);
        for (int i = 0; i < mH; ++i) {
            int r = rank[i];
            fl[i] = (r < k) ? (500 + r) : (2000 + r);
        }
        int fn = 1, fp = 3000;
        for (int w : W) {
            fe.push_back({w, outer_of[w]});
            if ((Wm >> w) & 1) fl.push_back(fn++);
            else fl.push_back(fp++);
        }
        uint64_t R[64]; for (int i = 0; i < N_tot; ++i) R[i] = (1ULL << i);
        vector<pair<int,int>> all_g1_pairs;
        int num_c = allow_r3_conn ? 3 : 2;
        for (int ci = 0; ci < num_c; ++ci) {
            const auto& comp = (ci == 0 ? comp1 : (ci == 1 ? comp2 : comp3));
            for (size_t i = 0; i < comp.size(); ++i)
                for (size_t j = i + 1; j < comp.size(); ++j) {
                    int u = comp[i], v = comp[j];
                    if (ci == 2 && !spec.allow_ab_edge && ((u == node_a && v == node_b) || (u == node_b && v == node_a)))
                        continue;
                    all_g1_pairs.push_back({u, v});
                }
        }
        shuffle(all_g1_pairs.begin(), all_g1_pairs.end(), rng);
        int lbl = 1000;
        for (auto [u, v] : all_g1_pairs) {
            if ((rng() % 100) < 30) continue;
            bool ok = true;
            for (int x = 0; x < N_tot; ++x) if (((R[x] >> u) & 1) && ((R[x] >> v) & 1)) { ok = false; break; }
            if (ok) {
                fe.push_back({u, v}); fl.push_back(lbl++);
                for (int x = 0; x < N_tot; ++x) {
                    if ((R[x] >> u) & 1) R[x] |= (1ULL << v);
                    else if ((R[x] >> v) & 1) R[x] |= (1ULL << u);
                }
            }
        }
        if (!is_good_explicit(N_tot, fe, fl)) return false;
    }
    return true;
}

int main() {
    int nH = 13;
    vector<pair<int,int>> edgesH = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {4,7},{7,6},{6,5},{5,3},
        {0,9},{9,8},{8,7},
        {1,12},{12,11},{11,10},{10,2}
    };
    vector<int> W = {0, 9, 8, 6, 5, 3, 2, 10, 11, 12, 1};
    int mH = (int)edgesH.size();

    vector<CaseSpec> cases = {
        {"Fail 1: {1,5} {3,12}", {{1,5},{3,12}}, {0,9,8,6}, {2,10,11}, false},
        {"Fail 2: {0,10} {2,9}", {{0,10},{2,9}}, {1,12,11}, {8,6,5,3}, true},
        {"Fail 3: {0,10} {2,9} {3,8}", {{0,10},{2,9},{3,8}}, {1,12,11}, {8,6,5,3}, true},
        {"Fail 4: {1,5,8} {3,12}", {{1,5,8},{3,12}}, {0,9,6}, {2,10,11}, false},
        {"Fail 5: {0,10} {2,9} {5,8}", {{0,10},{2,9},{5,8}}, {1,12,11}, {8,6,5,3}, true},
        {"Fail 6: {0,6} {1,5} {3,12}", {{1,5},{3,12},{0,6}}, {0,9,8,6}, {2,10,11}, false},
        {"Fail 7: {6,9} {1,5} {3,12}", {{1,5},{3,12},{6,9}}, {0,9,8,6}, {2,10,11}, false},
        {"Fail 8: {0,10} {2,6,9}", {{0,10},{2,6,9}}, {1,12,11}, {8,5,3}, true},
    };

    mt19937_64 rng(20261208);
    for (int mode : {0, 1}) {
        bool allow_r3 = (mode == 1);
        cout << "=== MODE " << mode << " (allow_r3_conn=" << allow_r3 << ") ===\n";
        for (size_t ci = 0; ci < cases.size(); ++ci) {
            const auto& sp = cases[ci];
            SepPenalty sep;
            sep.init(nH, edgesH, W, sp, allow_r3);
            bool solved = false;
            for (int restart = 0; restart < 80 && !solved; ++restart) {
                vector<int> ordH(mH); iota(ordH.begin(), ordH.end(), 0);
                shuffle(ordH.begin(), ordH.end(), rng);
                int k = rng() % (mH + 1);
                uint32_t Wm = 0, Wp = 0;
                for (int w : W) { if (rng() % 2) Wm |= (1u << w); else Wp |= (1u << w); }
                int ce = sep.eval(ordH, k, Wm, Wp);
                for (int step = 0; step < 3000; ++step) {
                    if (ce == 0) {
                        if (check_5band_separated(nH, edgesH, W, ordH, k, Wm, Wp, sp, allow_r3, 500, 10000 + ci + mode*100)) {
                            cout << "  [PASS] " << sp.name << " | 500/500 PASS (k=" << k << ")\n";
                            solved = true;
                            break;
                        }
                    }
                    int mv = rng() % 10;
                    if (mv < 6) {
                        int i = rng() % mH, j = rng() % mH; if (i == j) continue;
                        swap(ordH[i], ordH[j]);
                        int ne = sep.eval(ordH, k, Wm, Wp);
                        if (ne <= ce || (rng() % 100) < 6) ce = ne; else swap(ordH[i], ordH[j]);
                    } else if (mv < 7) {
                        int nk = rng() % (mH + 1);
                        int ne = sep.eval(ordH, nk, Wm, Wp);
                        if (ne <= ce || (rng() % 100) < 6) { ce = ne; k = nk; }
                    } else {
                        int w = W[rng() % W.size()];
                        uint32_t nWm = Wm ^ (1u << w), nWp = Wp ^ (1u << w);
                        int ne = sep.eval(ordH, k, nWm, nWp);
                        if (ne <= ce || (rng() % 100) < 6) { ce = ne; Wm = nWm; Wp = nWp; }
                    }
                }
            }
            if (!solved) cout << "  [UNSOLVED] " << sp.name << "\n";
        }
    }
    return 0;
}
