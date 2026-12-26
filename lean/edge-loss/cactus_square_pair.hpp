#pragma once

namespace {
// A square x,u,y,v,x. Two of its vertices have no external components.
// In the opposite case the bits 1,2 represent x,y and the inputs are u,v.
// In the adjacent case the bits represent x,u and the inputs are y,v.
// The entry x is always bare. Reflect the square to interchange u,v.
struct SquarePair {
    bool adjacent;
    struct Rule { int out, left, right, score; };
    vector<Rule> rules;

    void record(int i, int j, int k) {
        const auto &a = words[i], &b = words[j], &w = words[k];
        int best[2][2][2] = {}; // zero means no rule, positive values encode score+1
        bool seen[5][5][5][4] = {};
        vector<array<int,4>> todo{{0,0,0,3}};
        while (!todo.empty()) {
            auto [x,y,z,s] = todo.back();
            todo.pop_back();
            if (seen[x][y][z][s]) continue;
            seen[x][y][z][s] = true;
            // std::string has a zero terminator at size().
            char p = a[x], q = b[y], r = w[z];
            if (!p && !q && !r) {
                for (int h = 0; h <= !(s&1); ++h)
                    for (int l = 0; l <= 1; ++l) for (int m = 0; m <= 1; ++m) {
                        if (adjacent) {
                            if (s == 3 || (!l && (s&2)) || (!m && (s&1)) || (!l && !m)) continue;
                        } else if (s && (!l || !m)) continue;
                        auto &e = best[h][l][m];
                        e = max(e,1+peg_weight*__builtin_popcount(s));
                    }
                continue;
            }
            if (adjacent) {
                if (s&1) {
                    if (r == 'D') todo.push_back({x,y,z+1,s^1});
                    if ((q == 'D' && r == 'U') || (q == 'C' && r == 'L'))
                        todo.push_back({x,y+1,z+1,s^1});
                } else if (r == 'C') todo.push_back({x,y,z+1,s^1});
                if ((s == 3 && r == 'U') || (s == 1 && r == 'L'))
                    todo.push_back({x,y,z+1,s^3});
                if (((s&2) && p == 'L') || (!(s&2) && p == 'U'))
                    todo.push_back({x+1,y,z,s^2});
                if (((s&1) && q == 'L') || (!(s&1) && q == 'U'))
                    todo.push_back({x,y+1,z,s^1});
                if ((s == 2 && p == 'D') || (s == 3 && p == 'C'))
                    todo.push_back({x+1,y,z,s^3});
                if ((s == 1 && q == 'D') || (s == 3 && q == 'C'))
                    todo.push_back({x,y+1,z,s^3});
                if (p == 'D' && (((s&2) && q == 'C') || (!(s&2) && q == 'D')))
                    todo.push_back({x+1,y+1,z,s^2});
                if (q == 'D' && (((s&1) && p == 'C') || (!(s&1) && p == 'D')))
                    todo.push_back({x+1,y+1,z,s^1});
                if ((p == 'U' && q == 'C') || (q == 'U' && p == 'C') ||
                    (p == 'L' && q == 'D') || (q == 'L' && p == 'D'))
                    todo.push_back({x+1,y+1,z,s});
                continue;
            }
            if (s&1) {
                if (r == 'D') todo.push_back({x,y,z+1,s^1});
                if ((p == 'D' && r == 'U') || (p == 'C' && r == 'L'))
                    todo.push_back({x+1,y,z+1,s^1});
                if ((q == 'D' && r == 'U') || (q == 'C' && r == 'L'))
                    todo.push_back({x,y+1,z+1,s^1});
            } else if (r == 'C') todo.push_back({x,y,z+1,s^1});
            for (int h : {1,2}) {
                if (s&h) {
                    if (p == 'L') todo.push_back({x+1,y,z,s^h});
                    if (q == 'L') todo.push_back({x,y+1,z,s^h});
                    if (s != 3 && p == 'D') todo.push_back({x+1,y,z,s^3});
                    if (s != 3 && q == 'D') todo.push_back({x,y+1,z,s^3});
                    if ((p == 'D' && q == 'C') || (q == 'D' && p == 'C'))
                        todo.push_back({x+1,y+1,z,s^h});
                } else {
                    if (p == 'U') todo.push_back({x+1,y,z,s^h});
                    if (q == 'U') todo.push_back({x,y+1,z,s^h});
                }
            }
        }
        for (int h : {0,1}) for (int l : {0,1}) for (int m : {0,1})
            if (best[h][l][m]) rules.push_back({2*k+h,2*i+l,2*j+m,best[h][l][m]-1});
    }

    explicit SquarePair(bool side = false) : adjacent(side) {
        static_assert(W == 20);
        for (int i = 0; i < 19; ++i) for (int j = 0; j < 19; ++j)
            for (int k = 0; k < 19; ++k) record(i,j,k);
    }

    Profile apply(const Profile &a, const Profile &b) const {
        Profile p;
        p.t = adjacent ? a.t*(1-b.t) : int(a.t+b.t < 2);
        p.odd = (a.odd+b.odd+4) % 26;
        int shift = 4-peg_weight*(adjacent ? 1-a.t*b.t : 2-a.t-b.t);
        for (auto [k,i,j,v] : rules) if (a.v[i] != missing && b.v[j] != missing)
            p.v[k] = max(p.v[k],a.v[i]+b.v[j]+shift+v);
        p.normalize();
        return p;
    }
};
} // namespace
