// bft_decent_verifier.cpp
// Exact verifier for Bode-Farzad-Theis (2011) decent typed graphs (def:typed-graph-decent)
// plus Lemma 3 (star-separated cut) checker for comparison.

#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <cstdint>
#include <queue>
#include <chrono>
#include <functional>

using namespace std;

struct TypedGraph {
    string name;
    int n;
    vector<int> type; // 0, 1, or 2
    vector<pair<int,int>> edges;
};

struct SimplePath {
    int u, v; // endpoints
    int kind; // 0 = 2-simple (type2 -- type2), 1 = 1-simple (type1 u -- type2 v)
    vector<int> eidx; // sequence of edge indices along path from u to v
};

// Enumerate all 2-simple paths between type-2 vertices and all 1-simple paths between type-1 and type-2 vertices.
static void collect_paths(const TypedGraph& G, vector<SimplePath>& paths, bool& dist_violated) {
    dist_violated = false;
    int n = G.n;
    int m = (int)G.edges.size();
    vector<vector<pair<int,int>>> adj(n);
    for (int i = 0; i < m; ++i) {
        int a = G.edges[i].first, b = G.edges[i].second;
        adj[a].push_back({b, i});
        adj[b].push_back({a, i});
    }

    vector<int> cur_e;
    vector<bool> vis(n, false);

    // 2-simple paths between type-2 vertices (u < v to avoid duplicates)
    function<void(int, int)> dfs2 = [&](int start, int cur) {
        for (auto [nxt, ei] : adj[cur]) {
            if (vis[nxt]) continue;
            cur_e.push_back(ei);
            if (G.type[nxt] == 2) {
                if (nxt > start) {
                    if (cur_e.size() < 3) {
                        dist_violated = true;
                        cur_e.pop_back();
                        return;
                    }
                    paths.push_back({start, nxt, 0, cur_e});
                }
            } else {
                vis[nxt] = true;
                dfs2(start, nxt);
                vis[nxt] = false;
                if (dist_violated) { cur_e.pop_back(); return; }
            }
            cur_e.pop_back();
        }
    };

    for (int s = 0; s < n; ++s) {
        if (G.type[s] == 2) {
            vis[s] = true;
            dfs2(s, s);
            vis[s] = false;
            if (dist_violated) return;
        }
    }

    // 1-simple paths between type-1 vertex u and type-2 vertex v (interior vertices type-0)
    function<void(int, int)> dfs1 = [&](int start, int cur) {
        for (auto [nxt, ei] : adj[cur]) {
            if (vis[nxt]) continue;
            cur_e.push_back(ei);
            if (G.type[nxt] == 2) {
                if (cur_e.size() < 2) {
                    dist_violated = true;
                    cur_e.pop_back();
                    return;
                }
                paths.push_back({start, nxt, 1, cur_e});
            } else if (G.type[nxt] == 0) {
                vis[nxt] = true;
                dfs1(start, nxt);
                vis[nxt] = false;
                if (dist_violated) { cur_e.pop_back(); return; }
            }
            cur_e.pop_back();
        }
    };

    for (int s = 0; s < n; ++s) {
        if (G.type[s] == 1) {
            vis[s] = true;
            dfs1(s, s);
            vis[s] = false;
            if (dist_violated) return;
        }
    }
}

// Check if a strict edge ordering rank[e] in 0..m-1 with cutoff k (rank < k => negative, rank >= k => positive)
// satisfies all decent path conditions.
static bool check_decent_cutoff(const vector<SimplePath>& paths, const int* rank, int k) {
    for (const auto& P : paths) {
        int L = (int)P.eidx.size();
        // Identify imins on P (with strict labels, every local min is a single edge i in 0..L-1)
        // Edge i is a local min iff (i==0 || rank[e_i] < rank[e_{i-1}]) && (i==L-1 || rank[e_i] < rank[e_{i+1}]).
        // Edge i is an imin iff it is a local min AND ( (i > 0 && i < L-1) || rank[e_i] < k ).
        if (P.kind == 1) {
            // (b.1): there is an imin not containing u (i.e. i >= 1).
            bool ok = false;
            for (int i = 1; i < L; ++i) {
                int ri = rank[P.eidx[i]];
                if (ri < rank[P.eidx[i-1]] && (i == L-1 || ri < rank[P.eidx[i+1]])) {
                    // local min at i >= 1
                    if (i < L-1 || ri < k) {
                        ok = true;
                        break;
                    }
                }
            }
            if (!ok) return false;
        } else {
            // (a): either (a.2) >= 2 imins, OR (a.1) an imin i with a positive edge (< i) and a positive edge (> i).
            int imin_cnt = 0;
            bool a1_ok = false;
            // Precompute prefix/suffix has_pos
            int first_pos = L, last_pos = -1;
            for (int i = 0; i < L; ++i) {
                if (rank[P.eidx[i]] >= k) {
                    if (first_pos == L) first_pos = i;
                    last_pos = i;
                }
            }
            for (int i = 0; i < L; ++i) {
                int ri = rank[P.eidx[i]];
                if ((i == 0 || ri < rank[P.eidx[i-1]]) && (i == L-1 || ri < rank[P.eidx[i+1]])) {
                    if ((i > 0 && i < L-1) || ri < k) {
                        imin_cnt++;
                        if (first_pos < i && last_pos > i) a1_ok = true;
                    }
                }
            }
            if (imin_cnt < 2 && !a1_ok) return false;
        }
    }
    return true;
}

struct DecentResult {
    bool is_decent;
    bool timed_out;
    long long nodes;
    int best_k;
    vector<int> best_rank;
};

struct DecentSolver {
    int n, m;
    vector<pair<int,int>> edges;
    vector<SimplePath> paths;
    // Fast pruning structures:
    // For every 1-simple path of length 2: (e0, e1) where e0 touches type-1, e1 touches type-2:
    // MUST have rank[e1] < rank[e0] (and rank[e1] < k).
    vector<pair<int,int>> must_lt; // (a, b) means rank[a] < rank[b]
    // For every 2-simple path of length 3: (e0, e1, e2): CANNOT be monotone!
    vector<tuple<int,int,int>> no_mono3;

    // Edge-incident paths for early pruning?
    vector<int> rank_arr;
    int sol_k;
    vector<int> sol_rank;
    long long nodes;
    long long node_limit;
    bool timed_out;

    DecentResult solve(const TypedGraph& G, long long limit = 5000000LL) {
        n = G.n;
        edges = G.edges;
        m = (int)edges.size();
        paths.clear();
        bool dist_violated = false;
        collect_paths(G, paths, dist_violated);
        if (dist_violated) {
            return {false, false, 0, -1, {}};
        }
        // Build pruning constraints
        must_lt.clear();
        no_mono3.clear();
        for (const auto& P : paths) {
            if (P.kind == 1 && P.eidx.size() == 2) {
                must_lt.push_back({P.eidx[1], P.eidx[0]});
            } else if (P.kind == 0 && P.eidx.size() == 3) {
                no_mono3.push_back({P.eidx[0], P.eidx[1], P.eidx[2]});
            }
        }
        // Check if must_lt has a cycle (instant UNSAT)
        // Quick Floyd-Warshall or DFS on m edges
        vector<uint64_t> prereq(m, 0); // prereq[b] has bit a if a must be placed before b
        for (auto [a, b] : must_lt) prereq[b] |= (1ULL << a);
        for (int k = 0; k < m; ++k)
            for (int i = 0; i < m; ++i)
                if ((prereq[i] >> k) & 1ULL) prereq[i] |= prereq[k];
        for (int i = 0; i < m; ++i) {
            if ((prereq[i] >> i) & 1ULL) {
                return {false, false, 0, -1, {}};
            }
        }

        rank_arr.assign(m, -1);
        sol_k = -1;
        sol_rank.clear();
        nodes = 0;
        node_limit = limit;
        timed_out = false;

        uint32_t R[32];
        for (int i = 0; i < n; ++i) R[i] = (1u << i);
        bool ok = dfs(0, 0ULL, R, prereq);
        return {ok, timed_out, nodes, sol_k, sol_rank};
    }

    bool dfs(int depth, uint64_t used, const uint32_t* R, const vector<uint64_t>& prereq) {
        if (depth == m) {
            // Check if any cutoff k in 0..m makes it decent
            // Note: all must_lt[a, b] require rank[a] < k, so k >= max(rank[a]) + 1
            int min_k = 0;
            for (auto [a, b] : must_lt) {
                if (rank_arr[a] + 1 > min_k) min_k = rank_arr[a] + 1;
            }
            for (int k = min_k; k <= m; ++k) {
                if (check_decent_cutoff(paths, rank_arr.data(), k)) {
                    sol_k = k;
                    sol_rank = rank_arr;
                    return true;
                }
            }
            return false;
        }
        nodes++;
        if (nodes > node_limit) {
            timed_out = true;
            return false;
        }

        uint64_t unused = ((1ULL << m) - 1ULL) ^ used;

        // Forward check: every unused edge e must not already form a bad cycle
        for (uint64_t tmp = unused; tmp; tmp &= tmp - 1) {
            int e = __builtin_ctzll(tmp);
            int a = edges[e].first, b = edges[e].second;
            uint32_t ab = (1u << a) | (1u << b);
            for (int u = 0; u < n; ++u) {
                if ((R[u] & ab) == ab) return false;
            }
        }

        // Branch on an unused edge whose prereqs are satisfied
        for (uint64_t tmp = unused; tmp; tmp &= tmp - 1) {
            int e = __builtin_ctzll(tmp);
            if ((prereq[e] & used) != prereq[e]) continue;

            // Check no_mono3 pruning: if e is the 3rd edge of (e0,e1,e2) or 1st edge, check monotonicity
            bool mono_bad = false;
            for (const auto& [e0, e1, e2] : no_mono3) {
                if (e == e2 && rank_arr[e0] != -1 && rank_arr[e1] != -1 && rank_arr[e0] < rank_arr[e1]) {
                    mono_bad = true; break;
                }
                if (e == e0 && rank_arr[e2] != -1 && rank_arr[e1] != -1 && rank_arr[e2] < rank_arr[e1]) {
                    mono_bad = true; break;
                }
            }
            if (mono_bad) continue;

            rank_arr[e] = depth;
            uint32_t R2[32];
            int a = edges[e].first, b = edges[e].second;
            uint32_t ba = (1u << a), bb = (1u << b);
            for (int u = 0; u < n; ++u) {
                uint32_t ru = R[u];
                if (ru & ba) ru |= bb;
                if (ru & bb) ru |= ba;
                R2[u] = ru;
            }
            if (dfs(depth + 1, used | (1ULL << e), R2, prereq)) return true;
            rank_arr[e] = -1;
            if (timed_out) return false;
        }
        return false;
    }
};

// Build a k-wheel: center 0, cycle of k segments of lengths seg_len[i] >= 3.
// Anchors (type 0) connected to center 0.
// Successor of anchor = bogey (type 2), successor of bogey = spectator (type 0), rest = boobies (type 1).
TypedGraph make_wheel(const string& name, int center_type, const vector<int>& seg_lens) {
    TypedGraph G;
    G.name = name;
    G.type.push_back(center_type); // vertex 0 = center
    int cur = 1;
    vector<int> cycle;
    for (int L : seg_lens) {
        for (int i = 0; i < L; ++i) {
            int v = cur++;
            cycle.push_back(v);
            if (i == 0) {
                G.type.push_back(0); // anchor
                G.edges.push_back({0, v});
            } else if (i == 1) {
                G.type.push_back(2); // bogey
            } else if (i == 2) {
                G.type.push_back(0); // spectator
            } else {
                G.type.push_back(1); // booby
            }
        }
    }
    int C = (int)cycle.size();
    for (int i = 0; i < C; ++i) {
        G.edges.push_back({cycle[i], cycle[(i+1)%C]});
    }
    G.n = cur;
    return G;
}

void run_test(const TypedGraph& G, long long limit = 5000000LL) {
    auto t0 = chrono::steady_clock::now();
    DecentSolver solver;
    auto res = solver.solve(G, limit);
    auto t1 = chrono::steady_clock::now();
    double ms = chrono::duration<double, milli>(t1 - t0).count();
    cout << "[" << G.name << "] n=" << G.n << " m=" << G.edges.size()
         << " -> " << (res.is_decent ? "DECENT (FORBIDDEN!)" : (res.timed_out ? "TIMEOUT" : "NOT DECENT"))
         << " (nodes=" << res.nodes << ", " << ms << "ms)";
    if (res.is_decent) {
        cout << " k=" << res.best_k << " labels:";
        for (int i = 0; i < (int)G.edges.size(); ++i) {
            int lbl = res.best_rank[i] - res.best_k;
            if (lbl >= 0) lbl += 1; // nonzero
            cout << " (" << G.edges[i].first << "-" << G.edges[i].second << "):" << lbl;
        }
    }
    cout << "\n";
}

int main() {
    cout << "=== UNIT TESTS (BFT11 Examples) ===\n";
    // 1. exp:gluing:path-w-flag: length 2 path [1, 0, 2]
    run_test({"BFT11 Path-w-flag L=2 [1,0,2]", 3, {1, 0, 2}, {{0,1},{1,2}}});
    // 2. exp:gluing:alphaCycle: 5-cycle [2, 0, 1, 1, 0]
    run_test({"BFT11 alphaCycle C5 [2,0,1,1,0]", 5, {2, 0, 1, 1, 0}, {{0,1},{1,2},{2,3},{3,4},{4,0}}});
    // 3. Almost evil 2-wheel (center type 0, seg_lens {3,3}) -> DECENT!
    run_test(make_wheel("BFT11 Almost-evil 2-wheel", 0, {3, 3}));
    // 4. Evil 2-wheel (center type 1, seg_lens {3,3}) -> NOT DECENT!
    run_test(make_wheel("BFT11 Evil 2-wheel", 1, {3, 3}));
    // 5. Benign 2-wheel (center type 1, seg_lens {3,4}) -> DECENT!
    run_test(make_wheel("BFT11 Benign 2-wheel (3,4)", 1, {3, 4}));
    // 6. Almost evil 3-wheel (center type 0, seg_lens {3,3,3}) -> DECENT!
    run_test(make_wheel("BFT11 Almost-evil 3-wheel", 0, {3, 3, 3}));
    // 7. Evil 3-wheel (center type 1, seg_lens {3,3,3}) -> NOT DECENT!
    run_test(make_wheel("BFT11 Evil 3-wheel", 1, {3, 3, 3}), 2000000LL);

    cout << "\n=== WAVE 4: 2-VERTEX + 5-FACE CONFIGURATIONS ===\n";

    // Config 1: Two adjacent 5-faces around a high-deg vertex v (type 2):
    // f1 = (v, u1, x1, a1, b), f2 = (v, b, a2, x2, u2)
    // where u1, u2 have deg 2 (type 0), b has deg 3 (all 3 neighbors v,a1,a2 in H => type 0!),
    // x1, a1, a2, x2 have deg 3 (type 1).
    // Vertices: 0=v(2), 1=u1(0), 2=x1(1), 3=a1(1), 4=b(0), 5=a2(1), 6=x2(1), 7=u2(0)
    run_test({"2-adj-5face (d,2,3,3,3)+(d,3,3,3,2)", 8,
              {2, 0, 1, 1, 0, 1, 1, 0},
              {{0,1},{1,2},{2,3},{3,4},{4,0},{4,5},{5,6},{6,7},{7,0}}});

    // Config 2: Three adjacent 5-faces around a high-deg vertex v (type 2):
    // f1 = (v, u1, x1, a1, b1), f2 = (v, b1, c1, c2, b2), f3 = (v, b2, a2, x2, u2)
    // u1, b1, b2, u2 all type 0! x1, a1, c1, c2, a2, x2 all type 1!
    // Vertices: 0=v(2), 1=u1(0), 2=x1(1), 3=a1(1), 4=b1(0), 5=c1(1), 6=c2(1), 7=b2(0), 8=a2(1), 9=x2(1), 10=u2(0)
    run_test({"3-adj-5face (d,2,3,3,3)+(d,3^4)+(d,3,3,3,2)", 11,
              {2, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0},
              {{0,1},{1,2},{2,3},{3,4},{4,0},
               {4,5},{5,6},{6,7},{7,0},
               {7,8},{8,9},{9,10},{10,0}}});

    // Config 3: Two adjacent 5-faces sharing a 2-vertex-3-vertex path v-u-x:
    // f1 = (v, u, x, a1, b1), f2 = (v, u, x, a2, b2)
    // Wait: u has deg 2 (type 0), x has deg 3 (all 3 neighbors u,a1,a2 in H => type 0!).
    // If b1, b2 have deg 2 (type 0):
    run_test({"Butterfly (v,2,3,3,2)x2 sharing v-u-x", 7,
              {2, 0, 0, 1, 0, 1, 0},
              {{0,1},{1,2},{2,3},{3,4},{4,0},{2,5},{5,6},{6,0}}});

    // Config 4: Single 5-face (v, u, w, a, b) where v=type2, w=type2, u=deg2(0), a=deg3(1), b=deg3(1)
    // Wait: dist(v,w) = 2 via u! So NOT decent (dist between type-2 vertices must be >= 3!).
    run_test({"Single 5-face (d, 2, d', 3, 3) [dist 2]", 5,
              {2, 0, 2, 1, 1},
              {{0,1},{1,2},{2,3},{3,4},{4,0}}});

    // Config 5: Single 5-face (v, u, x, w, b) where v=type2, w=type2, u=deg2(0), x=deg3(1), b=deg2(0)
    // Wait: dist(v,w) = 2 via b! Still dist 2!
    // What about two 5-faces (v, u1, w1, ...) where v is 4-vertex (type 0!) and w1, w2 are type 2?
    // 4-vertex v (type 0!) adjacent to TWO 2-vertices u1, u2 (type 0), and two 3-vertices b1, b2 (type 1):
    // f1 = (v, u1, w1, ...)? No, if w1 is type 2 and v is type 0, dist(w1, b1) >= 2!
    // Let's test: 4-vertex v (type 0) with TWO 2-neighbors u1, u2 going to type-2 vertices w1, w2!
    // Path w1 - u1 - v - u2 - w2, plus b1, b2 (type 1) attached to v:
    // Vertices: 0=v(0), 1=u1(0), 2=w1(2), 3=u2(0), 4=w2(2), 5=b1(1), 6=b2(1)
    run_test({"4-vertex(0) with 2 deg-2 neighbors to type-2 + 2 type-1", 7,
              {0, 0, 2, 0, 2, 1, 1},
              {{0,1},{1,2},{0,3},{3,4},{0,5},{0,6}}});

    // Config 6: 4-vertex v (type 0) with ONE 2-neighbor u1 -> w1 (type 2) + three 3-neighbors (type 1)!
    // Vertices: 0=v(0), 1=u1(0), 2=w1(2), 3=b1(1), 4=b2(1), 5=b3(1)
    run_test({"4-vertex(0) with 1 deg-2 neighbor to type-2 + 3 type-1", 6,
              {0, 0, 2, 1, 1, 1},
              {{0,1},{1,2},{0,3},{0,4},{0,5}}});

    // Config 7: 4-vertex v (type 0) with 2-neighbor u1 -> w1(2) and 5-face (v, u1, w1, x, b1)
    // where x is deg 2 (0) or deg 3 (1)? Wait: if x is adjacent to w1(2), x MUST be type 0!
    // So if x has deg 2, or x has deg 3 with all neighbors in H.
    // What if 4-vertex v (type 0) has TWO opposite 5-faces (4, 3, 3, 3, 3) AND two 2-neighbors?!
    // Wait: if v has two 2-neighbors u1, u2 (opposite or adjacent):
    // Suppose v(0) is in a 5-face (v, u1, x1, a1, b1) where u1=deg2(0), x1=deg3(1), a1=deg3(1), b1=deg3(1),
    // and v's other two neighbors are c1(1), c2(1) (no type-2 vertices at all!).
    // WAIT: if there are NO type-2 vertices, ANY good edge-labeling is decent!!
    // That's just a matching-cut-like swell subgraph (type 0 and type 1 only)!

    // Config 8: 5-vertex v (type 0) with FIVE 5-faces? Wait: in a 5-vertex with 5 faces of (5,3,3,3,3),
    // if we take v + its 5 faces, all outer vertices have type 1, NO type-2 vertices => ALWAYS decent if swell!
    // (Wait: why isn't a 5-vertex surrounded by five (5,3,3,3,3)-faces a swell subgraph?
    // Because two outer type-1 vertices at distance 3 CAN share a common neighbor in G-H! That's why Lemma 3 is needed!)

    // Config 9: What about a 4-vertex v (type 0) with TWO 2-neighbors u1, u2 adjacent to the SAME 4+-vertex w (type 2)?
    // (That's a C4, forbidden by girth >= 5!)

    // Config 10: A 5-face (v, u, x, y, b) where v=type2, u=deg2(0), x=deg3(1), y=deg2(0), b=deg3(1)?
    // No, b adjacent to v(2) must be type 0.
    // What about a 5-face (v, u, x, y, b) where v=type2, u=deg2(0), x=deg3(1), y=deg3(1), b=deg2(0) -> that's alphaCycle!

    // Config 11: A d-vertex v (type 2) with a 2-neighbor u (type 0) -> x (type 0, deg 3),
    // where x is in two 5-faces (v, u, x, a1, w1) and (v, u, x, a2, w2) with w1, w2 type 2?
    // Wait: dist(v, w1) = 1 if vw1 is an edge! Not allowed for type-2.

    // Config 12: A 4-vertex v (type 0) with 2-neighbor u1 (0) -> w1 (2), and TWO adjacent (4,3,3,3,3)-5-faces:
    // f1 = (v, b1, c1, d1, b2), f2 = (v, b2, c2, d2, b3), plus edge v-u1-w1!
    // Here b1, b3 have deg 3 (type 1), b2 has deg 3 (all 3 neighbors v, d1, c2 in H => type 0!),
    // c1, d1, c2, d2 have deg 3 (type 1), u1(0), w1(2).
    // Vertices: 0=v(0), 1=u1(0), 2=w1(2), 3=b1(1), 4=c1(1), 5=d1(1), 6=b2(0), 7=c2(1), 8=d2(1), 9=b3(1)
    run_test({"4v(0) + deg2->w1(2) + 2 adj (4,3^4)-faces", 10,
              {0, 0, 2, 1, 1, 1, 0, 1, 1, 1},
              {{0,1},{1,2},{0,3},{3,4},{4,5},{5,6},{6,0},{6,7},{7,8},{8,9},{9,0}}});

    return 0;
}
