// Problem 08: Analyze minimal-radius chains over 3 steps (gen 9 -> 12) for the 4 critical directions,
// and compute 4-step lifting (gen 9 -> 13) for (8,3) and (1,-7).
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

struct Cut { int s, h; };
struct Layer {
    string w;
    vector<int> image, value;
    Layer(const string& t, int d, int e) : w(t), image(t.size() + 1), value(t.size() + 1) {
        for (size_t i = 0; i < t.size(); ++i) {
            value[i + 1] = value[i] + (t[i] == '0' ? d : (t[i] == '1' ? e : 0));
            image[i + 1] = image[i] + 3 + (t[i] == '0');
        }
    }
    bool good(int s, int h) const {
        return value[s] + value[s + 2 * h] == 2 * value[s + h] &&
               value[s + h] + value[s + 3 * h] == 2 * value[s + 2 * h];
    }
};

string expand(const string& t) {
    string u;
    u.reserve(t.size() * 4);
    for (char c : t) u += (c == '0' ? "0012" : (c == '1' ? "112" : "022"));
    return u;
}

vector<Cut> all9(const Layer& a) {
    vector<Cut> out;
    for (int h = 4096; h <= 4108; ++h)
        for (int s = 0; s + 3 * h <= int(a.w.size()); ++s)
            if (a.good(s, h)) out.push_back({s, h});
    return out;
}

vector<Cut> children_within(const Layer& a, const Layer& b, Cut from, int r) {
    vector<Cut> out;
    int z[4];
    for (int j = 0; j < 4; ++j) z[j] = a.image[from.s + j * from.h];
    for (int h = max(1, (z[3] - z[0] - 2 * r + 2) / 3); h <= (z[3] - z[0] + 2 * r) / 3; ++h) {
        int lo = 0, hi = int(b.w.size()) - 3 * h;
        for (int j = 0; j < 4; ++j) {
            lo = max(lo, z[j] - j * h - r);
            hi = min(hi, z[j] - j * h + r);
        }
        for (int s = lo; s <= hi; ++s)
            if (b.good(s, h)) out.push_back({s, h});
    }
    return out;
}

template <class F>
bool lifts(const Layer& a, const Layer& b, Cut from, int r, F continuation) {
    int z[4];
    for (int j = 0; j < 4; ++j) z[j] = a.image[from.s + j * from.h];
    for (int h = max(1, (z[3] - z[0] - 2 * r + 2) / 3); h <= (z[3] - z[0] + 2 * r) / 3; ++h) {
        int lo = 0, hi = int(b.w.size()) - 3 * h;
        for (int j = 0; j < 4; ++j) {
            lo = max(lo, z[j] - j * h - r);
            hi = min(hi, z[j] - j * h + r);
        }
        for (int s = lo; s <= hi; ++s)
            if (b.good(s, h) && continuation(Cut{s, h})) return true;
    }
    return false;
}

bool chain(const vector<Layer>& layers, const vector<Cut>& parents, int r, vector<Cut>& path) {
    auto walk = [&](auto& self, int gen, Cut pos) -> bool {
        path.push_back(pos);
        if (gen + 1 == int(layers.size())) return true;
        if (lifts(layers[gen], layers[gen + 1], pos, r, [&](Cut p) { return self(self, gen + 1, p); }))
            return true;
        path.pop_back();
        return false;
    };
    path.clear();
    for (auto p : parents)
        if (walk(walk, 0, p)) return true;
    return false;
}

int main() {
    string w9 = "0";
    for (int k = 0; k < 9; ++k) w9 = expand(w9);
    string w10 = expand(w9), w11 = expand(w10), w12 = expand(w11);

    struct Dir { int d, e, min_r3; };
    Dir dirs[4] = {{1, -7, 429}, {7, 2, 1300}, {7, 3, 1113}, {8, 3, 225}};

    cout << "=== Part 1: 3-step chain structure at Round-9 min_radius ===\n";
    for (auto [d, e, r] : dirs) {
        vector<Layer> L;
        L.emplace_back(w9, d, e);
        L.emplace_back(w10, d, e);
        L.emplace_back(w11, d, e);
        L.emplace_back(w12, d, e);
        auto parents = all9(L[0]);
        // Find minimum radius for 1-step, 2-step, 3-step per parent
        int surv1 = 0, surv2 = 0, surv3 = 0;
        for (auto p : parents) {
            auto c1 = children_within(L[0], L[1], p, r);
            if (!c1.empty()) ++surv1;
            bool ok2 = false, ok3 = false;
            for (auto q1 : c1) {
                auto c2 = children_within(L[1], L[2], q1, r);
                if (!c2.empty()) ok2 = true;
                for (auto q2 : c2) {
                    if (!children_within(L[2], L[3], q2, r).empty()) {
                        ok3 = true;
                        break;
                    }
                }
                if (ok3) break;
            }
            if (ok2) ++surv2;
            if (ok3) ++surv3;
        }
        // Also find step-by-step global min radius (1, 2, 3 steps)
        int r_step[4] = {0, 0, 0, 0};
        for (int st = 1; st <= 3; ++st) {
            vector<Layer> sub(L.begin(), L.begin() + st + 1);
            vector<Cut> route;
            int lo = -1, hi = r;
            while (lo + 1 < hi) {
                int mid = (lo + hi) / 2;
                if (chain(sub, parents, mid, route)) hi = mid;
                else lo = mid;
            }
            r_step[st] = hi;
        }
        cout << "(" << d << "," << e << "): parents=" << parents.size()
             << " step_min_r=(" << r_step[1] << "," << r_step[2] << "," << r_step[3] << ")"
             << " at r=" << r << " surv_parents=(gen10:" << surv1 << ",gen11:" << surv2 << ",gen12:" << surv3 << ")\n";
    }

    cout << "\n=== Part 2: 4-step lifting (gen 9 -> 13) for (8,3) and (1,-7) ===\n";
    string w13 = expand(w12);
    cout << "gen13 length=" << w13.size() << "\n";
    for (auto [d, e] : vector<pair<int,int>>{{8, 3}, {1, -7}}) {
        vector<Layer> L;
        L.emplace_back(w9, d, e);
        L.emplace_back(w10, d, e);
        L.emplace_back(w11, d, e);
        L.emplace_back(w12, d, e);
        L.emplace_back(w13, d, e);
        auto parents = all9(L[0]);
        vector<Cut> route;
        int cap = 4096;
        int hi = 1;
        while (hi < cap && !chain(L, parents, hi, route)) hi = min(2 * hi, cap);
        if (!chain(L, parents, hi, route)) {
            cout << "(" << d << "," << e << ") steps=4 absent_to=" << cap << "\n";
        } else {
            int lo = -1;
            while (lo + 1 < hi) {
                int mid = (lo + hi) / 2;
                if (chain(L, parents, mid, route)) hi = mid;
                else lo = mid;
            }
            chain(L, parents, hi, route);
            cout << d << " " << e << " steps 4 parents " << parents.size() << " min_radius " << hi;
            for (auto p : route) cout << " " << p.s << " " << p.h;
            cout << "\n";
        }
    }
    return 0;
}
