// Independent verification of small unicyclic exhaustive bounds (n=3..13)
// and explicit tight / near-tight witnesses (n=5, 9, 11, 16, 21, 26, 31).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

using namespace std;

struct Graph {
    int n = 0;
    vector<pair<int, int>> edges;
    vector<vector<int>> adj;
    vector<uint32_t> adj_mask;
};

Graph parse_graph(int n, const string &es) {
    Graph g;
    g.n = n;
    g.adj.assign(n, {});
    g.adj_mask.assign(n, 0);
    istringstream iss(es);
    string tok;
    while (iss >> tok) {
        auto p = tok.find('-');
        assert(p != string::npos);
        int u = stoi(tok.substr(0, p));
        int v = stoi(tok.substr(p + 1));
        assert(0 <= u && u < n && 0 <= v && v < n && u != v);
        assert(((g.adj_mask[u] >> v) & 1u) == 0);
        g.edges.push_back({u, v});
        g.adj[u].push_back(v);
        g.adj[v].push_back(u);
        g.adj_mask[u] |= (1u << v);
        g.adj_mask[v] |= (1u << u);
    }
    vector<uint8_t> vis(n, 0);
    vector<int> q{0};
    vis[0] = 1;
    for (size_t i = 0; i < q.size(); ++i)
        for (int v : g.adj[q[i]])
            if (!vis[v]) { vis[v] = 1; q.push_back(v); }
    assert((int)q.size() == n);
    return g;
}

int exact_alpha(const Graph &g) {
    auto solve_mis = [&](auto &&self, uint32_t alive) -> int {
        int forced = 0;
        bool ch = true;
        while (ch && alive) {
            ch = false;
            uint32_t tmp = alive;
            while (tmp) {
                int v = countr_zero(tmp);
                tmp &= tmp - 1;
                uint32_t nb = g.adj_mask[v] & alive;
                int deg = popcount(nb);
                if (deg == 0) {
                    forced++;
                    alive ^= (1u << v);
                    ch = true;
                } else if (deg == 1) {
                    int u = countr_zero(nb);
                    forced++;
                    alive &= ~((1u << v) | (1u << u));
                    ch = true;
                    tmp &= alive;
                }
            }
        }
        if (!alive) return forced;
        int bv = -1, bd = -1;
        uint32_t tmp = alive;
        while (tmp) {
            int v = countr_zero(tmp);
            tmp &= tmp - 1;
            int d = popcount(g.adj_mask[v] & alive);
            if (d > bd) { bd = d; bv = v; }
        }
        int take = 1 + self(self, alive & ~((1u << bv) | g.adj_mask[bv]));
        int skip = self(self, alive ^ (1u << bv));
        return forced + max(take, skip);
    };
    uint32_t all = (g.n == 32) ? ~uint32_t{0} : ((1u << g.n) - 1u);
    return solve_mis(solve_mis, all);
}

bool is_indep(const Graph &g, uint32_t s) {
    uint32_t m = s;
    while (m) {
        int u = countr_zero(m);
        m &= m - 1;
        if (g.adj_mask[u] & s) return false;
    }
    return true;
}

int replay_witness(const Graph &g, int x, const string &wstr) {
    vector<uint8_t> occ(g.n, 1);
    int cC = 0, cD = 0, cU = 0, cL = 0, cJ = 0, cost = 0;
    istringstream iss(wstr);
    string tok;
    while (iss >> tok) {
        char op = tok[0];
        auto lp = tok.find('('), rp = tok.find(')');
        assert(lp != string::npos && rp != string::npos);
        string inner = tok.substr(lp + 1, rp - lp - 1);
        for (char &ch : inner) if (ch == ',') ch = ' ';
        istringstream args(inner);
        int a = -1, b = -1, c = -1;
        if (op == 'D') {
            args >> a;
            assert(a == x && occ[x]);
            occ[x] = 0; cD++; cost++;
        } else if (op == 'C') {
            args >> a;
            assert(a == x && !occ[x]);
            occ[x] = 1; cC++;
        } else if (op == 'J') {
            args >> a >> b >> c;
            assert(((g.adj_mask[b] >> a) & 1u) && ((g.adj_mask[b] >> c) & 1u) && a != c);
            assert(occ[a] && occ[b] && !occ[c]);
            occ[a] = 0; occ[b] = 0; occ[c] = 1; cJ++; cost++;
        } else if (op == 'U') {
            args >> a >> b;
            assert(b == x && ((g.adj_mask[x] >> a) & 1u) && occ[a] && occ[x]);
            occ[a] = 0; occ[x] = 0; cU++; cost++;
        } else if (op == 'L') {
            args >> a >> b;
            assert(a == x && ((g.adj_mask[x] >> b) & 1u) && occ[x] && !occ[b]);
            occ[x] = 0; occ[b] = 1; cL++; cost++;
        } else {
            assert(false);
        }
    }
    for (auto [u, v] : g.edges) assert(!(occ[u] && occ[v]));
    int end_g = 0;
    for (int i = 0; i < g.n; ++i) end_g += occ[i];
    assert(cost == cJ + cD + cU + cL);
    assert(cost == (g.n - end_g) + cC - cU + cL);
    return cost;
}

int exact_m_bitset(const Graph &g, int x, int max_cost) {
    struct Jump { uint32_t req_occ, req_emp, xor_mask; };
    vector<Jump> jumps;
    for (int v = 0; v < g.n; ++v)
        for (int u : g.adj[v])
            for (int w : g.adj[v])
                if (u != w) jumps.push_back({(1u << u) | (1u << v), (1u << w), (1u << u) ^ (1u << v) ^ (1u << w)});

    size_t nwords = (size_t{1} << g.n) / 64;
    if (nwords == 0) nwords = 1;
    vector<uint64_t> vis(nwords, 0ULL);
    auto test_and_set = [&](uint32_t s) -> bool {
        uint64_t idx = s >> 6;
        uint64_t bit = 1ULL << (s & 63);
        if (vis[idx] & bit) return false;
        vis[idx] |= bit;
        return true;
    };

    uint32_t full = (g.n == 32) ? ~uint32_t{0} : ((1u << g.n) - 1u);
    vector<uint32_t> frontier{full};
    test_and_set(full);
    auto close_C = [&](vector<uint32_t> &layer) {
        for (size_t i = 0; i < layer.size(); ++i) {
            uint32_t s = layer[i];
            if (!((s >> x) & 1u)) {
                uint32_t ns = s | (1u << x);
                if (test_and_set(ns)) layer.push_back(ns);
            }
        }
    };
    close_C(frontier);

    for (int d = 0; d <= max_cost; ++d) {
        for (uint32_t s : frontier) if (is_indep(g, s)) return d;
        if (d == max_cost) break;
        vector<uint32_t> nxt;
        for (uint32_t s : frontier) {
            if ((s >> x) & 1u) {
                uint32_t nsd = s ^ (1u << x);
                if (test_and_set(nsd)) nxt.push_back(nsd);
                for (int y : g.adj[x]) {
                    uint32_t ns = s ^ (1u << x) ^ (1u << y);
                    if (test_and_set(ns)) nxt.push_back(ns);
                }
            }
            for (const auto &jp : jumps) {
                if ((s & jp.req_occ) == jp.req_occ && (s & jp.req_emp) == 0) {
                    uint32_t ns = s ^ jp.xor_mask;
                    if (test_and_set(ns)) nxt.push_back(ns);
                }
            }
        }
        close_C(nxt);
        frontier.swap(nxt);
    }
    assert(false);
    return -1;
}

void check_exhaustive_n3_13() {
    struct TreeInfo { int size; vector<int> children; };
    vector<TreeInfo> all_trees{{1, {}}};
    vector<vector<int>> trees_of_size(14);
    trees_of_size[1].push_back(0);
    for (int s = 2; s <= 11; ++s) {
        vector<int> cur;
        auto rec = [&](auto &&self, int rem, int max_id) -> void {
            if (rem == 0) {
                int id = (int)all_trees.size();
                all_trees.push_back({s, cur});
                trees_of_size[s].push_back(id);
                return;
            }
            for (int cs = min(rem, s - 1); cs >= 1; --cs) {
                for (int cid : trees_of_size[cs]) {
                    if (cid > max_id) continue;
                    cur.push_back(cid);
                    self(self, rem - cs, cid);
                    cur.pop_back();
                }
            }
        };
        rec(rec, s - 1, (int)all_trees.size() - 1);
    }

    const int expected_a001429[14] = {0, 0, 0, 1, 2, 5, 13, 33, 89, 240, 657, 1806, 5026, 13999};
    vector<uint64_t> vis((1u << 13) / 64, 0);
    int total_graphs = 0, tight_pairs = 0;

    for (int n = 3; n <= 13; ++n) {
        int graphs_n = 0, max_diff = -1000;
        for (int k = 3; k <= n; ++k) {
            vector<int> sizes(k);
            auto gen_comp = [&](auto &&self, int idx, int rem) -> void {
                if (idx == k) {
                    if (rem != 0) return;
                    vector<int> seq(k);
                    auto gen_tids = [&](auto &&self2, int pos) -> void {
                        if (pos == k) {
                            auto is_canon = [&]() {
                                for (int r = 0; r < k; ++r) {
                                    bool eq = true, less = false;
                                    for (int i = 0; i < k; ++i) {
                                        int a = seq[(r + i) % k], b = seq[i];
                                        if (a != b) { less = a < b; eq = false; break; }
                                    }
                                    if (!eq && less) return false;
                                    eq = true; less = false;
                                    for (int i = 0; i < k; ++i) {
                                        int a = seq[(r - i + k) % k], b = seq[i];
                                        if (a != b) { less = a < b; eq = false; break; }
                                    }
                                    if (!eq && less) return false;
                                }
                                return true;
                            };
                            if (!is_canon()) return;
                            graphs_n++;
                            Graph g;
                            g.n = n;
                            g.adj.assign(n, {});
                            g.adj_mask.assign(n, 0);
                            int nxt = k;
                            auto add_e = [&](int u, int v) {
                                g.edges.push_back({u, v});
                                g.adj[u].push_back(v);
                                g.adj[v].push_back(u);
                                g.adj_mask[u] |= (1u << v);
                                g.adj_mask[v] |= (1u << u);
                            };
                            auto add_t = [&](auto &&self3, int u, int tid) -> void {
                                for (int cid : all_trees[tid].children) {
                                    int v = nxt++;
                                    add_e(u, v);
                                    self3(self3, v, cid);
                                }
                            };
                            for (int i = 0; i < k; ++i) {
                                add_e(i, (i + 1) % k);
                                add_t(add_t, i, seq[i]);
                            }
                            int alpha = exact_alpha(g);
                            struct Jmp { uint32_t req_occ, req_emp, xm; };
                            vector<Jmp> jumps;
                            for (int v = 0; v < n; ++v)
                                for (int u : g.adj[v])
                                    for (int w : g.adj[v])
                                        if (u != w) jumps.push_back({(1u << u) | (1u << v), (1u << w), (1u << u) ^ (1u << v) ^ (1u << w)});
                            uint32_t full = (1u << n) - 1u;
                            size_t nwords = max<size_t>(1, (size_t{1} << n) / 64);
                            for (int x = 0; x < n; ++x) {
                                fill(vis.begin(), vis.begin() + nwords, 0ULL);
                                auto tas = [&](uint32_t s) -> bool {
                                    uint64_t idx = s >> 6, bit = 1ULL << (s & 63);
                                    if (vis[idx] & bit) return false;
                                    vis[idx] |= bit;
                                    return true;
                                };
                                vector<uint32_t> cur{full}, nxt_l;
                                tas(full);
                                for (size_t i = 0; i < cur.size(); ++i) {
                                    uint32_t s = cur[i];
                                    if (!((s >> x) & 1u)) {
                                        uint32_t ns = s | (1u << x);
                                        if (tas(ns)) cur.push_back(ns);
                                    }
                                }
                                int m_val = -1;
                                for (int d = 0; ; ++d) {
                                    for (uint32_t s : cur) if (is_indep(g, s)) { m_val = d; break; }
                                    if (m_val >= 0) break;
                                    nxt_l.clear();
                                    for (uint32_t s : cur) {
                                        if ((s >> x) & 1u) {
                                            uint32_t nsd = s ^ (1u << x);
                                            if (tas(nsd)) nxt_l.push_back(nsd);
                                            for (int y : g.adj[x]) {
                                                uint32_t ns = s ^ (1u << x) ^ (1u << y);
                                                if (tas(ns)) nxt_l.push_back(ns);
                                            }
                                        }
                                        for (const auto &jp : jumps) {
                                            if ((s & jp.req_occ) == jp.req_occ && (s & jp.req_emp) == 0) {
                                                uint32_t ns = s ^ jp.xm;
                                                if (tas(ns)) nxt_l.push_back(ns);
                                            }
                                        }
                                    }
                                    for (size_t i = 0; i < nxt_l.size(); ++i) {
                                        uint32_t s = nxt_l[i];
                                        if (!((s >> x) & 1u)) {
                                            uint32_t ns = s | (1u << x);
                                            if (tas(ns)) nxt_l.push_back(ns);
                                        }
                                    }
                                    cur.swap(nxt_l);
                                }
                                int diff = 5 * (m_val + alpha - n) - n;
                                max_diff = max(max_diff, diff);
                                assert(diff <= 0);
                                if (diff == 0) {
                                    tight_pairs++;
                                    assert(n == 5 && k == 4);
                                }
                            }
                            return;
                        }
                        for (int tid : trees_of_size[sizes[pos]]) {
                            seq[pos] = tid;
                            self2(self2, pos + 1);
                        }
                    };
                    gen_tids(gen_tids, 0);
                    return;
                }
                int min_s = 1, max_s = rem - (k - 1 - idx);
                for (int s = min_s; s <= max_s; ++s) {
                    sizes[idx] = s;
                    self(self, idx + 1, rem - s);
                }
            };
            gen_comp(gen_comp, 0, n);
        }
        assert(graphs_n == expected_a001429[n]);
        total_graphs += graphs_n;
        if (n == 5) assert(max_diff == 0);
        else assert(max_diff <= -1);
    }
    assert(total_graphs == 21871 && tight_pairs == 1);
    cout << "EXHAUSTIVE_N3_13 graphs=" << total_graphs << " tight_pairs=" << tight_pairs << "\n";
}

void check_witness(const string &name, int n, int x, const string &es,
                   int exp_alpha, int exp_m, const string &wstr) {
    Graph g = parse_graph(n, es);
    assert((int)g.edges.size() == n);
    int alpha = exact_alpha(g);
    int w_cost = replay_witness(g, x, wstr);
    int m = exact_m_bitset(g, x, w_cost);
    int d = m + alpha - n;
    assert(alpha == exp_alpha && m == exp_m && w_cost == exp_m);
    cout << "WITNESS " << name << " n=" << n << " x=" << x << " alpha=" << alpha
         << " m=" << m << " d=" << d << " 5d-n=" << (5 * d - n) << "\n";
}

} // namespace

int main() {
    check_exhaustive_n3_13();

    check_witness("A5", 5, 4, "0-1 0-3 1-2 2-3 3-4", 3, 3,
                  "U(3,4) C(4) J(1,2,3) J(4,3,2) C(4)");
    check_witness("N11_unique", 11, 4,
                  "0-1 0-3 1-2 1-4 2-3 3-5 3-8 5-6 6-7 8-9 9-10", 7, 6,
                  "U(1,4) C(4) J(3,0,1) J(4,1,0) C(4) J(6,5,3) J(8,3,5) J(10,9,8)");
    check_witness("Hit1_n16", 16, 4,
                  "0-1 0-3 1-2 1-4 2-3 3-5 3-13 5-6 6-7 6-10 7-8 8-9 10-11 11-12 13-14 14-15",
                  10, 9,
                  "U(1,4) C(4) J(3,0,1) J(4,1,0) C(4) J(6,5,3) J(13,3,5) J(8,7,6) J(10,6,7) J(12,11,10) J(15,14,13)");
    check_witness("Hit2_n16", 16, 14,
                  "0-1 0-3 1-2 2-3 3-4 4-5 5-6 5-12 6-7 7-8 7-11 8-9 9-10 12-13 13-14 13-15",
                  10, 9,
                  "U(13,14) C(14) J(5,12,13) J(14,13,12) C(14) J(7,6,5) J(4,5,6) J(0,3,4) J(2,1,0) J(9,8,7) J(11,7,8)");
    check_witness("Hit1_n21", 21, 4,
                  "0-1 0-3 1-2 1-4 2-3 3-5 3-13 5-6 6-7 6-10 7-8 8-9 10-11 11-12 13-14 14-15 14-18 15-16 16-17 18-19 19-20",
                  13, 12,
                  "U(1,4) C(4) J(3,0,1) J(4,1,0) C(4) J(6,5,3) J(13,3,5) J(8,7,6) J(10,6,7) J(12,11,10) J(18,14,13) J(16,15,14) J(20,19,18) J(18,14,15)");
    check_witness("Hit2_n21", 21, 8,
                  "0-1 0-3 0-4 1-2 2-3 4-5 5-6 5-10 6-7 7-8 7-9 10-11 11-12 11-13 13-14 14-15 14-18 15-16 16-17 18-19 19-20",
                  13, 12,
                  "U(7,8) C(8) J(5,6,7) J(8,7,6) C(8) J(0,4,5) J(2,1,0) J(10,5,4) J(4,0,1) J(13,11,10) J(18,14,13) J(16,15,14) J(20,19,18) J(18,14,15)");
    check_witness("Hit2_n26", 26, 8,
                  "0-1 0-3 0-4 1-2 2-3 4-5 5-6 5-10 6-7 7-8 7-9 10-11 11-12 11-13 13-14 14-15 14-18 15-16 16-17 16-23 17-21 18-19 19-20 21-22 23-24 24-25",
                  16, 15,
                  "D(8) J(6,7,8) J(4,5,6) J(11,10,5) J(14,13,11) J(16,15,14) J(21,17,16) J(23,16,17) J(25,24,23) J(18,14,15) J(20,19,18) J(1,0,4) J(4,5,10) J(10,11,13) J(3,2,1)");
    check_witness("Hit2_n31", 31, 8,
                  "0-1 0-3 0-4 1-2 2-3 4-5 5-6 5-10 6-7 7-8 7-9 10-11 11-12 11-13 13-14 14-15 14-18 15-16 16-17 16-23 17-21 18-19 19-20 19-28 20-26 21-22 23-24 24-25 26-27 28-29 29-30",
                  19, 18,
                  "D(8) J(6,7,8) J(4,5,6) J(1,0,4) J(3,2,1) J(11,10,5) J(4,5,10) J(14,13,11) J(10,11,13) J(16,15,14) J(18,14,15) J(21,17,16) J(23,16,17) J(20,19,18) J(25,24,23) J(27,26,20) J(29,28,19) J(18,19,28)");

    // T9 = leaf(0) + H8 closures (all 7 deg-2 closures satisfy 5d - 9 <= -9)
    check_witness("T9_c0_2", 9, 0, "0-1 1-2 1-8 2-3 3-4 3-7 4-5 5-6 0-2", 5, 4, "U(2,0) J(7,3,2) J(2,1,0) J(5,4,3)");
    check_witness("T9_c0_3", 9, 0, "0-1 1-2 1-8 2-3 3-4 3-7 4-5 5-6 0-3", 6, 3, "U(1,0) J(4,3,0) J(6,5,4)");
    check_witness("T9_c0_4", 9, 0, "0-1 1-2 1-8 2-3 3-4 3-7 4-5 5-6 0-4", 5, 4, "U(1,0) C(0) U(4,0) C(0) J(6,5,4) J(3,4,5)");
    check_witness("T9_c0_5", 9, 0, "0-1 1-2 1-8 2-3 3-4 3-7 4-5 5-6 0-5", 6, 3, "U(1,0) J(4,5,0) J(7,3,4)");
    check_witness("T9_c0_6", 9, 0, "0-1 1-2 1-8 2-3 3-4 3-7 4-5 5-6 0-6", 5, 3, "U(1,0) J(5,6,0) J(3,4,5)");
    check_witness("T9_c0_7", 9, 0, "0-1 1-2 1-8 2-3 3-4 3-7 4-5 5-6 0-7", 5, 4, "U(7,0) J(2,1,0) J(4,3,2) J(6,5,4)");
    check_witness("T9_c0_8", 9, 0, "0-1 1-2 1-8 2-3 3-4 3-7 4-5 5-6 0-8", 5, 4, "U(8,0) J(2,1,0) J(4,3,2) J(6,5,4)");

    return 0;
}
