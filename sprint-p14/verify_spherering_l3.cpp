#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <string>
#include <vector>

using namespace std;

struct Graph {
    int n = 0;
    vector<pair<int, int>> edges;
    vector<vector<int>> adj;
    vector<uint64_t> adj_mask;
    string name;

    void add_edge(int u, int v) {
        if (u == v) return;
        if (u > v) swap(u, v);
        edges.push_back({u, v});
    }

    void finalize() {
        sort(edges.begin(), edges.end());
        edges.erase(unique(edges.begin(), edges.end()), edges.end());
        adj.assign(n, {});
        adj_mask.assign(n, 0);
        for (auto [u, v] : edges) {
            adj[u].push_back(v);
            adj[v].push_back(u);
            if (n <= 64) {
                adj_mask[u] |= (1ULL << v);
                adj_mask[v] |= (1ULL << u);
            }
        }
    }
};

Graph build_sphere_ring(int m, bool sym_diag) {
    int k = 4 * m;
    Graph g;
    int u = 0, v = 1;
    int cur = 2;
    vector<int> w(k);
    for (int i = 0; i < k; ++i) w[i] = cur++;
    vector<int> ui(k, -1), vi(k, -1);
    for (int i = 0; i < k; ++i) {
        if (i % 2 == 0) { ui[i] = cur++; vi[i] = cur++; }
        else if (i % 4 == 1) { ui[i] = cur++; }
        else { vi[i] = cur++; }
    }
    vector<int> ai(k, -1), bi(k, -1);
    for (int i = 0; i < k; ++i) {
        if (i % 4 == 1) {
            int a = cur++;
            ai[i] = a;
            g.add_edge(a, w[(i - 1 + k) % k]);
            g.add_edge(a, vi[(i + 1) % k]);
        } else if (i % 4 == 3) {
            int b = cur++;
            bi[i] = b;
            if (sym_diag) {
                g.add_edge(b, w[(i + 1) % k]);
                g.add_edge(b, ui[(i - 1 + k) % k]);
            } else {
                g.add_edge(b, w[(i - 1 + k) % k]);
                g.add_edge(b, ui[(i + 1) % k]);
            }
        }
    }
    g.n = cur;
    for (int i = 0; i < k; ++i) {
        g.add_edge(w[i], w[(i + 1) % k]);
        if (ui[i] != -1) { g.add_edge(u, ui[i]); g.add_edge(ui[i], w[i]); }
        if (vi[i] != -1) { g.add_edge(v, vi[i]); g.add_edge(vi[i], w[i]); }
    }
    g.name = "SphereRing(m=" + to_string(m) + ",sym=" + to_string(sym_diag) + ")";
    g.finalize();
    return g;
}

// Verify Lemma 3 cut (V1, V2) with explicit labeling of G[V2]
bool verify_lemma3_labeling(const Graph& g, const vector<int>& in_V2, const vector<pair<int,int>>& e2, const vector<int>& order) {
    // 1. Check deg_{V1}(v) <= 1 for all v in V2
    map<int, vector<int>> stars;
    for (int v = 0; v < g.n; ++v) {
        if (!in_V2[v]) continue;
        int c = 0;
        for (int u : g.adj[v]) {
            if (!in_V2[u]) {
                c++;
                stars[u].push_back(v);
            }
        }
        if (c > 1) return false;
    }
    // 2. Check G[V2] labeling is good and no p in V2 reaches two vertices in the same star
    vector<int> v2_list;
    map<int, int> id;
    for (int v = 0; v < g.n; ++v) if (in_V2[v]) { id[v] = v2_list.size(); v2_list.push_back(v); }
    int k = v2_list.size();
    vector<uint64_t> R(k, 0);
    for (int i = 0; i < k; ++i) R[i] = 1ULL << i;
    for (int idx : order) {
        int a = id[e2[idx].first], b = id[e2[idx].second];
        for (int p = 0; p < k; ++p) {
            bool ha = (R[p] >> a) & 1;
            bool hb = (R[p] >> b) & 1;
            if (ha && hb) return false; // not good
        }
        for (int p = 0; p < k; ++p) {
            bool ha = (R[p] >> a) & 1;
            bool hb = (R[p] >> b) & 1;
            if (ha) R[p] |= (1ULL << b);
            else if (hb) R[p] |= (1ULL << a);
        }
    }
    for (auto& [center, leaves] : stars) {
        if (leaves.size() <= 1) continue;
        uint64_t smask = 0;
        for (int x : leaves) smask |= (1ULL << id[x]);
        for (int p = 0; p < k; ++p) {
            if (__builtin_popcountll(R[p] & smask) >= 2) return false;
        }
    }
    return true;
}

// Check the generalized pole-star V2 on SphereRing(m, sym):
// Take v=1 (South pole, deg 3m), omit one deg-3 neighbor vi[0], take all other neighbors of v,
// and for every deg-3 neighbor vi[2j] (j=1..m-1), also include its deg-2 diagonal neighbor ai[2j-1] (or wait, ai is at i%4==1, attached to vi[(i+1)%k]).
// Actually: let's just check V2 = {1} U (N(1) \ {vi[0]}) U {ai[4j+1] for j=0..m-1 where vi[4j+2] in V2}!
void test_pole_star_cut(int m, bool sym) {
    Graph g = build_sphere_ring(m, sym);
    int k = 4 * m;
    // Find vertex 1's neighbors
    int v = 1;
    // Pick the first deg-3 neighbor of v to stay in V1
    int omit = -1;
    for (int x : g.adj[v]) if (g.adj[x].size() == 3) { omit = x; break; }
    vector<int> in_V2(g.n, 0);
    in_V2[v] = 1;
    for (int x : g.adj[v]) {
        if (x == omit) continue;
        in_V2[x] = 1;
        if (g.adj[x].size() == 3) {
            // Add its deg-2 neighbor
            for (int y : g.adj[x]) {
                if (g.adj[y].size() == 2) in_V2[y] = 1;
            }
        }
    }
    vector<pair<int,int>> e2;
    for (auto [a, b] : g.edges) if (in_V2[a] && in_V2[b]) e2.push_back({a, b});
    // Construct explicit ordering of e2 (tree!):
    // First: all edges (v, x) where x is a leaf (deg 1 in G[V2])
    // Second: all edges (x, y) where x is a neighbor of v of deg 2 in G[V2] and y is its deg-2 leaf
    // Third: all edges (v, x) where x has deg 2 in G[V2]
    vector<int> deg2_in_V2(g.n, 0);
    for (auto [a, b] : e2) { deg2_in_V2[a]++; deg2_in_V2[b]++; }
    vector<int> order;
    for (int i = 0; i < (int)e2.size(); ++i) {
        auto [a, b] = e2[i];
        int other = (a == v) ? b : (b == v ? a : -1);
        if (other != -1 && deg2_in_V2[other] == 1) order.push_back(i);
    }
    for (int i = 0; i < (int)e2.size(); ++i) {
        auto [a, b] = e2[i];
        if (a != v && b != v) order.push_back(i);
    }
    for (int i = 0; i < (int)e2.size(); ++i) {
        auto [a, b] = e2[i];
        int other = (a == v) ? b : (b == v ? a : -1);
        if (other != -1 && deg2_in_V2[other] >= 2) order.push_back(i);
    }
    bool ok = verify_lemma3_labeling(g, in_V2, e2, order);
    int sz = accumulate(in_V2.begin(), in_V2.end(), 0);
    cout << g.name << ": |V2|=" << sz << " |E(G[V2])|=" << e2.size()
         << " is_tree=" << ((int)e2.size() == sz - 1 ? "YES" : "NO")
         << " Lemma3_VERIFIED=" << (ok ? "YES" : "NO") << "\n";
}

int main() {
    for (int m = 2; m <= 6; ++m) {
        for (bool sym : {false, true}) {
            test_pole_star_cut(m, sym);
        }
    }
    return 0;
}
