// p14d3_cut_verify_c1_r16b.cpp
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <random>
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

int main() {
    cout << "=== 1. C1 FAIL #2 ({0,10},{2,7},{4,9}) WITH R1/R3 SEPARATED (500/500 TEST) ===\n";
    vector<pair<int,int>> edges = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {1,5},{5,6},{6,7},{7,0},
        {3,8},{8,9},{9,10},{10,2}
    };
    // Exact verified H-labels (with 3-4=2009 H+, 4-0=505 H-, 2-3=502 H-, 3-8=503 H-, 8-9=2004 H+, 9-10=508 H-, 10-2=2008 H+):
    vector<int> h_lbl = {
        2002, 501, 502, 2009, 505,
        504, 2005, 506, 509,
        503, 2004, 508, 2008
    };
    assert(is_good_explicit(11, edges, h_lbl));

    vector<int> r1_nodes = {12, 14, 15, 16, 18, 19};
    vector<int> r3_nodes = {11, 13, 17, 20, 21};
    int NN = 22;
    mt19937_64 rng(20261208);
    int pass = 0;
    for (int tr = 0; tr < 500; ++tr) {
        vector<pair<int,int>> fe = edges;
        vector<int> fl = h_lbl;
        // F1^- (< 500): 0a(1), 4c4(3)
        fe.push_back({0, 11}); fl.push_back(1);
        fe.push_back({4, 13}); fl.push_back(3);
        // F1^+ (> 2009): 7b(3000), 10a(3001), 2b(3002), 9c9(3003), 1c1(3004), 5c5(3005), 6c6(3006), 8c8(3007)
        fe.push_back({7, 12}); fl.push_back(3000);
        fe.push_back({10, 11}); fl.push_back(3001);
        fe.push_back({2, 12}); fl.push_back(3002);
        fe.push_back({9, 13}); fl.push_back(3003);
        fe.push_back({1, 14}); fl.push_back(3004);
        fe.push_back({5, 15}); fl.push_back(3005);
        fe.push_back({6, 16}); fl.push_back(3006);
        fe.push_back({8, 17}); fl.push_back(3007);

        uint64_t R[32]; for (int i = 0; i < NN; ++i) R[i] = (1ULL << i);
        int lbl = 1000;
        for (const auto& comp : {r1_nodes, r3_nodes}) {
            vector<pair<int,int>> pairs;
            for (size_t i = 0; i < comp.size(); ++i)
                for (size_t j = i + 1; j < comp.size(); ++j)
                    pairs.push_back({comp[i], comp[j]});
            shuffle(pairs.begin(), pairs.end(), rng);
            for (auto [u, v] : pairs) {
                if (rng() % 3 == 0) continue;
                bool ok = true;
                for (int x = 0; x < NN; ++x) if (((R[x] >> u) & 1) && ((R[x] >> v) & 1)) { ok = false; break; }
                if (ok) {
                    fe.push_back({u, v}); fl.push_back(lbl++);
                    for (int x = 0; x < NN; ++x) {
                        if ((R[x] >> u) & 1) R[x] |= (1ULL << v);
                        else if ((R[x] >> v) & 1) R[x] |= (1ULL << u);
                    }
                }
            }
        }
        if (!is_good_explicit(NN, fe, fl)) {
            cout << "  FAIL at trial " << tr << "!\n";
            break;
        }
        pass++;
    }
    cout << "  C1 Fail #2 ({0,10},{2,7},{4,9}) with R1/R3 separated: " << pass << "/500 PASS!\n";

    // Also verify Fail #1 ({0,10},{2,7}) by checking 4 and 9 as distinct singletons (even with an edge between 13 and 22 in R3)!
    int pass1 = 0;
    vector<int> r3_nodes_1 = {11, 13, 17, 20, 21, 22}; // 22 = c4, 13 = c9
    int NN1 = 23;
    for (int tr = 0; tr < 500; ++tr) {
        vector<pair<int,int>> fe = edges;
        vector<int> fl = h_lbl;
        fe.push_back({0, 11}); fl.push_back(1);
        fe.push_back({4, 22}); fl.push_back(3);
        fe.push_back({7, 12}); fl.push_back(3000);
        fe.push_back({10, 11}); fl.push_back(3001);
        fe.push_back({2, 12}); fl.push_back(3002);
        fe.push_back({9, 13}); fl.push_back(3003);
        fe.push_back({1, 14}); fl.push_back(3004);
        fe.push_back({5, 15}); fl.push_back(3005);
        fe.push_back({6, 16}); fl.push_back(3006);
        fe.push_back({8, 17}); fl.push_back(3007);

        uint64_t R[32]; for (int i = 0; i < NN1; ++i) R[i] = (1ULL << i);
        int lbl = 1000;
        for (const auto& comp : {r1_nodes, r3_nodes_1}) {
            vector<pair<int,int>> pairs;
            for (size_t i = 0; i < comp.size(); ++i)
                for (size_t j = i + 1; j < comp.size(); ++j)
                    pairs.push_back({comp[i], comp[j]});
            shuffle(pairs.begin(), pairs.end(), rng);
            for (auto [u, v] : pairs) {
                if (rng() % 3 == 0) continue;
                bool ok = true;
                for (int x = 0; x < NN1; ++x) if (((R[x] >> u) & 1) && ((R[x] >> v) & 1)) { ok = false; break; }
                if (ok) {
                    fe.push_back({u, v}); fl.push_back(lbl++);
                    for (int x = 0; x < NN1; ++x) {
                        if ((R[x] >> u) & 1) R[x] |= (1ULL << v);
                        else if ((R[x] >> v) & 1) R[x] |= (1ULL << u);
                    }
                }
            }
        }
        if (!is_good_explicit(NN1, fe, fl)) {
            cout << "  Fail #1 FAIL at trial " << tr << "!\n";
            break;
        }
        pass1++;
    }
    cout << "  C1 Fail #1 ({0,10},{2,7}) with R1/R3 separated: " << pass1 << "/500 PASS!\n";

    return 0;
}
