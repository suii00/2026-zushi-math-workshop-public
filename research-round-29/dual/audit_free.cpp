// Read raw lower bounds. No search and no truncation. The individual
// synchronization rules are checked separately from the four-bit actions.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif

namespace {
using namespace std;
constexpr int singles = 38, count_v = 44, none = -100000;
constexpr array<array<int,2>,6> pairs{{
    {2,5}, {2,14}, {2,29}, {5,8}, {5,10}, {5,11}
}};
constexpr array<int,19> fee{0,0,-1,1,0,1,-1,0,-1,0,2,1,0,1,-1,0,0,0,2};
struct Vector {
    int t = 0, leaf = 0;
    array<int,count_v> v;
    Vector() { v.fill(none); }
    bool covered_by(const vector<Vector> &c) const {
        for (auto &a : c) {
            if (a.t != t || a.leaf != leaf) continue;
            int i = 0;
            while (i < count_v && a.v[i] <= v[i]) ++i;
            if (i == count_v) return true;
        }
        return false;
    }
};
struct Sum { int k,a,b,c,d; };
vector<Sum> sums;
void inputs() {
    string kind;
    while (cin >> kind && kind != "tables") {
        Sum r{};
        cin >> r.k >> r.a;
        if (kind == "S") {
            cin >> r.c;
            r.b = r.a; r.d = r.c;
        } else {
            assert(kind == "P");
            cin >> r.b >> r.c >> r.d;
        }
        auto valid = [](int a, int b) {
            return (0 <= a && a < singles && 0 <= b && b < singles) ||
                   (singles <= a && a < count_v && b == -1);
        };
        assert(cin && 0 <= r.k && r.k < count_v && valid(r.a,r.b) && valid(r.c,r.d));
        sums.push_back(r);
    }
    assert(cin && kind == "tables" && sums.size() == 1644);
}

using Set = vector<Vector>;
Set read_set() {
    int n = 0;
    cin >> n;
    assert(cin && 0 < n && n < 2000);
    Set s(n);
    for (auto &p : s) {
        cin >> p.t >> p.leaf;
        assert((p.t == 0 || p.t == 1) && (p.leaf == 0 || p.leaf == 1));
        for (int &v : p.v) {
            cin >> v;
            assert(cin && (v == -1000 || (-248 <= v && v <= 186)));
            if (v == -1000) v = none;
        }
    }
    return s;
}

int correction;
Vector attach(const Vector &x, const Vector &y) {
    Vector z;
    int lost = min(x.t,y.t);
    z.t = x.t-lost;
    for (auto [k,a,b,c,d] : sums) {
        int l = x.v[a] + (b < 0 ? 0 : x.v[b]);
        int r = y.v[c] + (d < 0 ? 0 : y.v[d]);
        z.v[k] = max(z.v[k],l+r);
    }
    for (int i = 0; i < count_v; ++i) {
        int &w = z.v[i];
        if (w < -10000) w = none;
        else {
            w += 2*correction*lost;
            if (i < singles) w = (w+2001)/2-1000;
        }
    }
    for (int i = singles; i < count_v; ++i) {
        auto [a,b] = pairs[i-singles];
        if (z.v[a] != none && z.v[b] != none)
            z.v[i] = max(z.v[i],z.v[a]+z.v[b]);
    }
    return z;
}

void verify(int unit) {
    int tag = 0;
    cin >> tag;
    assert(cin && tag == unit);
    correction = unit == 6 ? 31 : 21;
    Vector point;
    point.t = point.leaf = 1;
    point.v[0] = point.v[6] = unit;
    point.v[2] = point.v[3] = unit-31;
    const Set stars = read_set();
    assert(point.covered_by(stars));
    for (auto &v : stars) assert(attach(v,point).covered_by(stars));
    cout << "unit " << unit << " stars " << stars.size() << '\n';
    Set right;
    for (int k = 0; k < 5; ++k) {
        const Set all = read_set();
        for (auto &s : stars) assert(s.covered_by(all));
        int min_game = 1000, min_du = 1000, min_local = 1000;
        if (k == 0) {
            right = all;
            for (auto &p : all) {
                int score = none;
                for (int i = 0; i < 19; ++i)
                    score = max(score,p.v[2*i]-31*fee[i]);
                min_game = min(min_game,score);
                if (p.leaf) continue;
                min_du = min(min_du,max(p.v[2],p.v[4]+31));
                min_local = min(min_local,max(p.v[2],p.v[4]));
            }
            cout << "min game " << min_game << " du " << min_du
                 << " local " << min_local << '\n';
            assert(min_game >= (unit == 6 ? 1 : 5));
            assert(min_du >= (unit == 6 ? -4 : -2));
            assert(min_local >= (unit == 6 ? -18 : -23));
        }
        int checks = 0;
        for (auto &p : all) for (auto &q : right) if (!q.leaf) {
            assert(attach(p,q).covered_by(all));
            ++checks;
        }
        right.clear();
        int bad = 0, with_leaf = 0;
        for (auto &p : all) {
            bool keep = false;
            for (auto &q : all) {
                if (p.leaf && q.leaf) continue;
                const auto left = attach(p,q);
                if (max(left.v[2],left.v[4]) >= -3) continue;
                const auto rev = attach(q,p);
                if (max(rev.v[2],rev.v[4]) >= -3) continue;
                keep = true;
                ++bad;
                with_leaf += p.leaf;
            }
            if (keep) right.push_back(p);
        }
        cout << k << ' ' << all.size() << ' ' << checks << ' ' << right.size()
             << ' ' << bad << ' ' << with_leaf << '\n';
        assert(right.empty() == (k == 4));
    }
}
} // namespace

int main() {
    inputs();
    verify(6);
    verify(10);
    std::string extra;
    assert(!(std::cin >> extra));
}
