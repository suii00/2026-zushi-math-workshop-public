#pragma once

namespace {
// Add two leaves to y. The outside vertex will touch both new leaves.
// tab[j][i] is the best contribution Peg * (# occupied new leaves) using
// input i at y and output j on the two leaves as a joint boundary.
template<int Peg, int Offset>
struct TwinTable {
    int tab[S][S];

    TwinTable() {
        for (auto &row : tab) for (int &value : row) value = missing;
        for (int i = 0; i < W; ++i)
            for (const auto &w : expand(words[i],8))
                for (int j = 0; j < W; ++j) record(i,w,j);
    }

    void record(int i, const string &w, int j) {
        const auto &d = words[j];
        vector<array<int,3>> todo{{0,0,3}};
        bool seen[9][5][4] = {};
        while (!todo.empty()) {
            auto [a,b,s] = todo.back();
            todo.pop_back();
            if (seen[a][b][s]) continue;
            seen[a][b][s] = true;
            char in = a == static_cast<int>(w.size()) ? 0 : w[a];
            char out = b == static_cast<int>(d.size()) ? 0 : d[b];
            if (!in && !out) {
                int score = Peg * __builtin_popcount(s);
                for (int t = 0; t <= !s; ++t)
                    for (int k = !!s; k <= 1; ++k) {
                        int &v = tab[2*j+t][2*i+k];
                        v = max(v,score);
                    }
                continue;
            }
            for (int h : {1,2}) {
                if (s & h) {
                    if (in == 'L') todo.push_back({a+1,b,s^h});
                    if (in == 'D' && s != 3) todo.push_back({a+1,b,s^3});
                    // X is a transfer between the leaves over the future parent.
                    if (out == 'X' && s != 3) todo.push_back({a,b+1,s^3});
                    if (out == 'D') todo.push_back({a,b+1,s^h});
                    if ((out == 'U' && in == 'D') || (out == 'L' && in == 'C'))
                        todo.push_back({a+1,b+1,s^h});
                } else {
                    if (in == 'U') todo.push_back({a+1,b,s^h});
                    if (out == 'C') todo.push_back({a,b+1,s^h});
                }
            }
        }
    }

    Profile operator()(const Profile &p) const {
        Profile q;
        q.t = 1;
        int shift = Offset + Peg * (p.t - 2);
        for (int a = 0; a < S; ++a)
            for (int i = 0; i < S; ++i)
                if (p.v[i] != missing && tab[a][i] != missing)
                    q.v[a] = max(q.v[a],p.v[i] + shift + tab[a][i]);
        for (int a = 0; a < N; ++a)
            for (int i = S; i < N; ++i) if (p.v[i] != missing) {
                auto [j,k] = slots[i-S];
                auto [b,c] = a < S ? pair(a,a) : slots[a-S];
                for (int pass = 0; pass < 2; ++pass) {
                    if (tab[b][j] != missing && tab[c][k] != missing) {
                        int v = p.v[i] + 2*shift + tab[b][j] + tab[c][k];
                        if (a < S) v = (v + (v > 0)) / 2;
                        q.v[a] = max(q.v[a],v);
                    }
                    swap(j,k);
                }
            }
        q.normalize();
        return q;
    }
};
} // namespace
