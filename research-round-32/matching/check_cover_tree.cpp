// Read the rules from cover_rules.py. Generate a certificate and verify closure.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "Run with assertions enabled."
#endif

namespace {
using namespace std;
constexpr int S = 40, N = 52, missing = -1000;
using Pair = array<int,2>;
vector<Pair> sums;
vector<array<int,3>> singles;
vector<array<int,5>> combined;

void read_rules() {
    auto valid = [](int i, int j) {
        return (0 <= i && i < S && 0 <= j && j < S)
            || (S <= i && i < N && j == -1);
    };
    char type;
    while (cin >> type) {
        int k, i, j, u, v;
        if (type == 'A') {
            cin >> i >> j;
            assert(cin);
            assert(0 <= i && i < j && j < S);
            sums.push_back({i,j});
        } else if (type == 'S') {
            cin >> k >> i >> j;
            assert(cin);
            assert(0 <= k && k < S && 0 <= i && i < S && 0 <= j && j < S);
            singles.push_back({k,i,j});
        } else {
            assert(type == 'P');
            cin >> k >> i >> j >> u >> v;
            assert(cin);
            assert(0 <= k && k < N && valid(i,j) && valid(u,v));
            combined.push_back({k,i,j,u,v});
        }
    }
    assert(sums.size() == N-S && singles.size() == 1110 && combined.size() == 1932);
}

struct Table {
    bool one = false, forced = false;
    array<int,N> f;
    Table() { f.fill(missing); }
    int sum(int i, int j) const {
        if (j == -1) return f[i];
        if (f[i] == missing || f[j] == missing) return missing;
        return f[i] + f[j];
    }
};

Table merge(const Table &x, const Table &y, bool trim) {
    Table z;
    z.forced = x.forced && !y.forced;
    int bonus = x.forced && y.forced ? 3 : 0;
    for (auto [k,i,j] : singles) {
        if (x.f[i] == missing || y.f[j] == missing) continue;
        z.f[k] = max(z.f[k], x.f[i]+y.f[j]+bonus);
    }
    for (auto [k,i,j,u,v] : combined) {
        int a = x.sum(i,j), b = y.sum(u,v);
        if (a == missing || b == missing) continue;
        int bound = a+b+2*bonus;
        if (k < S) bound = (bound+(bound>0))/2; // ceil for both signs
        z.f[k] = max(z.f[k], bound);
    }
    for (int k = S; k < N; ++k) {
        auto [i,j] = sums[k-S];
        z.f[k] = max(z.f[k], z.sum(i,j));
    }
    if (trim) for (int i = 0; i < N; ++i) {
        int m = i < S ? 1 : 2;
        z.f[i] = z.f[i] < -7*m ? missing : min(z.f[i],4*m);
    }
    return z;
}

bool weaker(const Table &p, const Table &q) {
    if (p.forced != q.forced || p.one != q.one) return false;
    for (int i = 0; i < N; ++i) if (p.f[i] > q.f[i]) return false;
    return true;
}
using Family = vector<Table>;
bool covers(const Family &family, const Table &q) {
    return any_of(family.begin(), family.end(), [&](auto &p){return weaker(p,q);});
}

Family search(Family current) {
    for (;;) {
        Family next = current;
        bool changed = false;
        for (auto &x : current) for (auto &y : current) {
            if (y.one) continue;
            auto z = merge(x,y,true);
            if (covers(next,z)) continue;
            erase_if(next, [&](auto &p){return weaker(z,p);});
            next.push_back(z);
            changed = true;
        }
        if (!changed) return current;
        current.swap(next);
    }
}
} // namespace

int main() {
    read_rules();
    Table leaf;
    leaf.one = leaf.forced = true;
    leaf.f[0] = leaf.f[6] = 0;    // empty word and DC
    leaf.f[2] = leaf.f[3] = -2;   // D, either root condition
    Family stars;
    for (Table q=leaf; !covers(stars,q); q=merge(q,leaf,true)) stars.push_back(q);
    auto trees = search(stars);

    // Verify every required inclusion with *untrimmed* outputs.
    assert(covers(stars,leaf));
    for (auto &p : stars) {
        assert(covers(stars,merge(p,leaf,false)));
        assert(covers(trees,p));
    }
    size_t pairs=0, first_u=0, need_l=0, use_d=0;
    for (auto &p : trees) {
        if (!p.one) {
            if (p.f[4] >= -2) ++first_u;
            else if (p.f[18] >= 0) ++need_l;
            else {
                assert(p.forced && p.f[2] >= 1);
                ++use_d;
            }
        }
        for (auto &q : trees) if (!q.one) {
            assert(covers(trees,merge(p,q,false)));
            ++pairs;
        }
    }
    cout << "rules " << singles.size() << ' ' << combined.size()
         << " stars " << stars.size() << " trees " << trees.size() << '\n'
         << "ordered pairs " << pairs << " U " << first_u
         << " UL " << need_l << " D " << use_d << '\n';
}
