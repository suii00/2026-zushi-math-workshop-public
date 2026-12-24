#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;

struct Graph {
    int n = 0;
    vector<pair<int, int>> edges;
    vector<vector<int>> adj;
    vector<vector<int>> faces; // primal faces (for planar gluing!)
    string name;

    void build_adj() {
        adj.assign(n, {});
        for (auto [u, v] : edges) {
            adj[u].push_back(v);
            adj[v].push_back(u);
        }
    }
};

int compute_girth(const Graph& g) {
    int best = 1e9;
    vector<int> dist(g.n), par(g.n);
    for (int s = 0; s < g.n; ++s) {
        fill(dist.begin(), dist.end(), -1);
        fill(par.begin(), par.end(), -1);
        queue<int> q;
        dist[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            if (2 * dist[u] + 1 >= best) break;
            for (int v : g.adj[u]) {
                if (dist[v] == -1) { dist[v] = dist[u] + 1; par[v] = u; q.push(v); }
                else if (par[u] != v) best = min(best, dist[u] + dist[v] + 1);
            }
        }
    }
    return best;
}

int min_degree(const Graph& g) {
    int d = 1e9;
    for (int v = 0; v < g.n; ++v) d = min(d, (int)g.adj[v].size());
    return d;
}

bool is_connected(const Graph& g) {
    if (g.n == 0) return true;
    vector<int> vis(g.n, 0);
    queue<int> q;
    vis[0] = 1; q.push(0);
    int cnt = 0;
    while (!q.empty()) {
        int u = q.front(); q.pop(); ++cnt;
        for (int v : g.adj[u]) if (!vis[v]) { vis[v] = 1; q.push(v); }
    }
    return cnt == g.n;
}

struct MatchingCutSolver {
    const Graph& g;
    int n;
    vector<int> col, trail;
    MatchingCutSolver(const Graph& g) : g(g), n(g.n), col(g.n, -1) {}

    bool assign_and_propagate(int start_v, int start_c) {
        queue<int> q;
        if (col[start_v] != -1) return col[start_v] == start_c;
        col[start_v] = start_c; trail.push_back(start_v); q.push(start_v);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            int cu = col[u], opp = 0;
            for (int v : g.adj[u]) if (col[v] == 1 - cu) ++opp;
            if (opp > 1) return false;
            if (opp == 1) {
                for (int v : g.adj[u]) if (col[v] == -1) {
                    col[v] = cu; trail.push_back(v); q.push(v);
                }
            }
            for (int v : g.adj[u]) {
                if (col[v] == -1) {
                    int c0 = 0, c1 = 0;
                    for (int w : g.adj[v]) {
                        if (col[w] == 0) ++c0; else if (col[w] == 1) ++c1;
                    }
                    if (c0 >= 2 && c1 >= 2) return false;
                    if (c0 >= 2) { col[v] = 0; trail.push_back(v); q.push(v); }
                    else if (c1 >= 2) { col[v] = 1; trail.push_back(v); q.push(v); }
                } else {
                    int cv = col[v], vopp = 0;
                    for (int w : g.adj[v]) if (col[w] == 1 - cv) ++vopp;
                    if (vopp > 1) return false;
                    if (vopp == 1) {
                        for (int w : g.adj[v]) if (col[w] == -1) {
                            col[w] = cv; trail.push_back(w); q.push(w);
                        }
                    }
                }
            }
        }
        return true;
    }

    void undo(size_t mark) {
        while (trail.size() > mark) { col[trail.back()] = -1; trail.pop_back(); }
    }

    bool dfs() {
        int best_v = -1, best_score = -1;
        for (int v = 0; v < n; ++v) {
            if (col[v] != -1) continue;
            int colored_nb = 0;
            for (int w : g.adj[v]) if (col[w] != -1) ++colored_nb;
            int score = colored_nb * 100 + (int)g.adj[v].size();
            if (score > best_score) { best_score = score; best_v = v; }
        }
        if (best_v == -1) return true;
        for (int c = 0; c <= 1; ++c) {
            size_t mark = trail.size();
            if (assign_and_propagate(best_v, c) && dfs()) return true;
            undo(mark);
        }
        return false;
    }

    bool solve(int* cut_sz = nullptr) {
        vector<int> vis(n, 0);
        vector<pair<int, int>> tree_edges;
        queue<int> q;
        vis[0] = 1; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : g.adj[u]) if (!vis[v]) {
                vis[v] = 1; tree_edges.push_back({u, v}); q.push(v);
            }
        }
        if ((int)tree_edges.size() != n - 1) return true;
        for (size_t i = 0; i < tree_edges.size(); ++i) {
            fill(col.begin(), col.end(), -1);
            trail.clear();
            bool ok = assign_and_propagate(0, 0);
            for (size_t j = 0; j < i && ok; ++j) ok = assign_and_propagate(tree_edges[j].second, 0);
            if (ok) ok = assign_and_propagate(tree_edges[i].first, 0) && assign_and_propagate(tree_edges[i].second, 1);
            if (ok && dfs()) {
                if (cut_sz) {
                    int s = 0;
                    for (auto [u, v] : g.edges) if (col[u] != col[v]) ++s;
                    *cut_sz = s;
                }
                return true;
            }
        }
        return false;
    }
};

int eval_labeling(const Graph& g, const vector<int>& perm, vector<int>* bad_pos = nullptr) {
    int n = g.n, words = (n + 63) / 64;
    if (bad_pos) bad_pos->clear();
    vector<uint64_t> r(n * words, 0);
    for (int v = 0; v < n; ++v) r[v * words + (v >> 6)] = 1ULL << (v & 63);
    int pen = 0;
    for (int idx = 0; idx < (int)perm.size(); ++idx) {
        auto [u, v] = g.edges[perm[idx]];
        int hit = 0;
        uint64_t* ru = &r[u * words];
        uint64_t* rv = &r[v * words];
        for (int k = 0; k < words; ++k) {
            uint64_t a = ru[k], b = rv[k], inter = a & b;
            if (inter) hit += __builtin_popcountll(inter);
            ru[k] = a | b; rv[k] = a | b;
        }
        if (hit) { pen += hit; if (bad_pos) bad_pos->push_back(idx); }
    }
    return pen;
}

bool verify_good_independent(const Graph& g, const vector<int>& perm) {
    int n = g.n, m = g.edges.size();
    vector<int> label(m);
    for (int i = 0; i < m; ++i) label[perm[i]] = i;
    vector<vector<pair<int, int>>> adj(n);
    for (int i = 0; i < m; ++i) {
        adj[g.edges[i].first].push_back({g.edges[i].second, label[i]});
        adj[g.edges[i].second].push_back({g.edges[i].first, label[i]});
    }
    for (int s = 0; s < n; ++s) {
        vector<int> seen(n, 0);
        vector<pair<int, int>> stk = {{s, -1}};
        seen[s] = 1;
        while (!stk.empty()) {
            auto [u, last_l] = stk.back(); stk.pop_back();
            for (auto [v, l] : adj[u]) {
                if (l > last_l) {
                    if (seen[v]) return false;
                    seen[v] = 1;
                    stk.push_back({v, l});
                }
            }
        }
    }
    return true;
}

bool find_good_labeling_sa(const Graph& g, vector<int>& out_perm, int max_steps = 80000, int restarts = 5, uint64_t seed = 42) {
    int m = g.edges.size();
    mt19937_64 rng(seed);
    vector<int> perm(m), cand(m), bad_pos;
    iota(perm.begin(), perm.end(), 0);
    for (int r = 0; r < restarts; ++r) {
        shuffle(perm.begin(), perm.end(), rng);
        int cur_e = eval_labeling(g, perm, &bad_pos);
        if (cur_e == 0) { out_perm = perm; return true; }
        double T0 = 2.0, T1 = 0.05;
        for (int step = 0; step < max_steps; ++step) {
            double T = T0 * pow(T1 / T0, (double)step / max_steps);
            cand = perm;
            if ((rng() % 10) < 6 && !bad_pos.empty()) {
                int bi = bad_pos[rng() % bad_pos.size()];
                int i = (rng() % 2 == 0) ? bi : (int)(rng() % (bi + 1));
                int j = rng() % m;
                if (i != j) {
                    int val = cand[i];
                    if (i < j) for (int k = i; k < j; ++k) cand[k] = cand[k + 1];
                    else for (int k = i; k > j; --k) cand[k] = cand[k - 1];
                    cand[j] = val;
                }
            } else {
                int i = rng() % m, j = rng() % m;
                swap(cand[i], cand[j]);
            }
            int nxt_e = eval_labeling(g, cand);
            if (nxt_e == 0) { out_perm = cand; return true; }
            int diff = nxt_e - cur_e;
            if (diff <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-diff / T)) {
                perm.swap(cand); cur_e = nxt_e; eval_labeling(g, perm, &bad_pos);
            }
        }
    }
    return false;
}

// Build dual graph AND its primal faces (which are the vertices of G*!)
Graph dual_from_faces_with_primal_faces(const vector<vector<int>>& gstar_faces, const string& name) {
    int F = gstar_faces.size();
    map<pair<int, int>, int> dart_to_face;
    int max_v = -1;
    for (int f = 0; f < F; ++f) {
        int k = gstar_faces[f].size();
        for (int i = 0; i < k; ++i) {
            int u = gstar_faces[f][i], v = gstar_faces[f][(i + 1) % k];
            dart_to_face[{u, v}] = f;
            max_v = max(max_v, u);
        }
    }
    int Vstar = max_v + 1;
    Graph g; g.n = F; g.name = name;
    set<pair<int, int>> es;
    // Build outgoing darts around each vertex of G* to trace dual faces
    vector<vector<int>> out_nbs(Vstar);
    for (auto& [d, f] : dart_to_face) out_nbs[d.first].push_back(d.second);

    for (auto& [d, f1] : dart_to_face) {
        auto it = dart_to_face.find({d.second, d.first});
        if (it == dart_to_face.end()) continue;
        int f2 = it->second;
        if (f1 < f2) es.insert({f1, f2});
    }
    g.edges.assign(es.begin(), es.end());
    g.build_adj();

    // Trace each primal face (around each vertex u of G*)
    for (int u = 0; u < Vstar; ++u) {
        if (out_nbs[u].empty()) continue;
        int start_v = out_nbs[u][0];
        vector<int> pface;
        int cur_v = start_v;
        int safety = 0;
        do {
            int f = dart_to_face[{u, cur_v}];
            pface.push_back(f);
            // In face f, find edge (u, cur_v); the edge BEFORE u in f is (prev_v, u)
            auto& Fvec = gstar_faces[f];
            int k = Fvec.size();
            int pos = find(Fvec.begin(), Fvec.end(), u) - Fvec.begin();
            int prev_v = Fvec[(pos - 1 + k) % k];
            cur_v = prev_v;
            if (++safety > 100) break;
        } while (cur_v != start_v);
        if ((int)pface.size() >= 3) g.faces.push_back(pface);
    }
    return g;
}

Graph make_snub_dual(const vector<vector<int>>& P_faces, const string& name) {
    map<pair<int, int>, int> dart_id;
    vector<pair<int, int>> darts;
    map<int, int> next_f, prev_f;
    for (auto& f : P_faces) {
        int k = f.size();
        vector<int> fids(k);
        for (int i = 0; i < k; ++i) {
            pair<int, int> d = {f[i], f[(i + 1) % k]};
            int id = darts.size();
            dart_id[d] = id; darts.push_back(d); fids[i] = id;
        }
        for (int i = 0; i < k; ++i) {
            next_f[fids[i]] = fids[(i + 1) % k];
            prev_f[fids[(i + 1) % k]] = fids[i];
        }
    }
    int D = darts.size();
    vector<int> twin(D), next_v(D);
    for (int i = 0; i < D; ++i) twin[i] = dart_id[{darts[i].second, darts[i].first}];
    for (int i = 0; i < D; ++i) next_v[i] = twin[prev_f[i]];

    vector<vector<int>> snub_faces;
    vector<int> vis(D, 0);
    for (int i = 0; i < D; ++i) {
        if (vis[i]) continue;
        vector<int> f; int cur = i;
        while (!vis[cur]) { vis[cur] = 1; f.push_back(cur); cur = next_f[cur]; }
        snub_faces.push_back(f);
    }
    fill(vis.begin(), vis.end(), 0);
    for (int i = 0; i < D; ++i) {
        if (vis[i]) continue;
        vector<int> f; int cur = i;
        while (!vis[cur]) { vis[cur] = 1; f.push_back(cur); cur = next_v[cur]; }
        snub_faces.push_back(f);
    }
    for (int i = 0; i < D; ++i) snub_faces.push_back({i, twin[i], next_f[i]});
    return dual_from_faces_with_primal_faces(snub_faces, name);
}

// Glue g1 (along face f1_idx) and g2 (along face f2_idx) with cyclic rotation `rot` (and reversed orientation)
Graph glue_along_face(const Graph& g1, int f1_idx, const Graph& g2, int f2_idx, int rot, const string& name) {
    const auto& F1 = g1.faces[f1_idx];
    const auto& F2 = g2.faces[f2_idx];
    int k = F1.size();
    vector<int> map2(g2.n, -1);
    int next_id = g1.n;
    for (int i = 0; i < k; ++i) {
        int u1 = F1[i];
        int u2 = F2[(rot - i + k) % k];
        map2[u2] = u1;
    }
    for (int v = 0; v < g2.n; ++v) if (map2[v] == -1) map2[v] = next_id++;

    Graph res;
    res.n = next_id;
    res.name = name;
    set<pair<int, int>> es(g1.edges.begin(), g1.edges.end());
    for (auto [u, v] : g2.edges) {
        int a = map2[u], b = map2[v];
        if (a > b) swap(a, b);
        es.insert({a, b});
    }
    res.edges.assign(es.begin(), es.end());
    res.build_adj();
    for (int i = 0; i < (int)g1.faces.size(); ++i) if (i != f1_idx) res.faces.push_back(g1.faces[i]);
    for (int i = 0; i < (int)g2.faces.size(); ++i) if (i != f2_idx) {
        vector<int> nf;
        for (int v : g2.faces[i]) nf.push_back(map2[v]);
        res.faces.push_back(nf);
    }
    return res;
}

vector<vector<int>> make_cube_faces() {
    return {{0,1,2,3}, {7,6,5,4}, {0,4,5,1}, {1,5,6,2}, {2,6,7,3}, {3,7,4,0}};
}
vector<vector<int>> make_ico_faces() {
    return {
        {0,1,2},{0,2,3},{0,3,4},{0,4,5},{0,5,1},
        {1,6,2},{2,7,3},{3,8,4},{4,9,5},{5,10,1},
        {6,7,2},{7,8,3},{8,9,4},{9,10,5},{10,6,1},
        {11,7,6},{11,8,7},{11,9,8},{11,10,9},{11,6,10}
    };
}

int main() {
    Graph pi = make_snub_dual(make_cube_faces(), "Pentagonal_Icositetrahedron(n=38)");
    Graph ph = make_snub_dual(make_ico_faces(), "Pentagonal_Hexecontahedron(n=92)");

    vector<Graph> pool = {pi, ph};

    // Glue 2 Pentagonal Icositetrahedra along a 5-face with all 5 rotations!
    for (int rot = 0; rot < 5; ++rot) {
        pool.push_back(glue_along_face(pi, 0, pi, 0, rot, "2xPI_rot" + to_string(rot)));
    }
    // Glue 3 Pentagonal Icositetrahedra!
    Graph pi2 = glue_along_face(pi, 0, pi, 0, 1, "2xPI");
    for (int f_idx : {0, 5, 10, 15, 20}) {
        if (f_idx < (int)pi2.faces.size()) {
            pool.push_back(glue_along_face(pi2, f_idx, pi, 0, 2, "3xPI_f" + to_string(f_idx)));
        }
    }
    // Glue 4 and 5 Pentagonal Icositetrahedra randomly!
    mt19937_64 rng(42);
    Graph cur = pi;
    for (int c = 2; c <= 6; ++c) {
        int fi = rng() % cur.faces.size();
        cur = glue_along_face(cur, fi, pi, 0, rng() % 5, to_string(c) + "xPI_chain");
        pool.push_back(cur);
    }
    // Glue PI + PH!
    for (int rot = 0; rot < 5; ++rot) {
        pool.push_back(glue_along_face(pi, 0, ph, 0, rot, "PI+PH_rot" + to_string(rot)));
    }

    int mc_free = 0;
    for (auto& g : pool) {
        int girth = compute_girth(g);
        int md = min_degree(g);
        MatchingCutSolver mcs(g);
        int csz = -1;
        bool has_mc = mcs.solve(&csz);
        if (!has_mc) ++mc_free;
        vector<int> perm;
        auto t0 = chrono::steady_clock::now();
        bool good = find_good_labeling_sa(g, perm, 100000, 5, 123);
        auto t1 = chrono::steady_clock::now();
        double ms = chrono::duration<double, milli>(t1 - t0).count();
        bool ver = (good && g.n <= 200) ? verify_good_independent(g, perm) : false;
        map<int, int> degs;
        for (int v = 0; v < g.n; ++v) degs[g.adj[v].size()]++;
        cout << g.name << ": n=" << g.n << " m=" << g.edges.size()
             << " delta=" << md << " girth=" << girth
             << " has_MC=" << (has_mc ? ("YES(sz=" + to_string(csz) + ")") : "NO!!!")
             << " good=" << (good ? "YES" : "NO!!!") << (ver ? "(VER)" : "")
             << " (" << ms << " ms) degs=";
        for (auto [d, c] : degs) cout << d << ":" << c << " ";
        cout << "\n";
    }
    cout << "MC-free count in glued/snub pool: " << mc_free << "/" << pool.size() << "\n";
    return 0;
}
