// 任意の連結成分を一つの入口でつなぐ。C++20、外部入力なし。
#include "forest_tables.hpp"

namespace {
constexpr int E = kinds;
using Classes = array<Family, kinds + 1>;

vector<array<int, 3>> productions() {
    vector<array<int, 3>> result;
    for (auto [x, y, z] : grammar) result.push_back({x, y, z});
    result.push_back({F, E, F});
    result.push_back({E, Z, E});
    return result;
}

Classes initial() {
    Classes state;
    state[W] = {white};
    state[F] = {black};
    // 外部成分で D が -5, 0, 5 以上のいずれか。各行には二つの和もある。
    for (auto [d, u, uc] : array<array<int, 3>, 3>{{
        {-5, 5, 5}, {0, 0, 0}, {5, missing, -5}
    }}) {
        Table p;
        p.f[slot("D")] = d;
        p.f[slot("U")] = u;
        p.f[slot("UC")] = uc;
        for (string s : {"U", "UC"}) {
            int i = pair_slot(slot("D"), slot(s));
            assert(i >= singles && i < slots);
            p.f[i] = 0;
        }
        state[E].push_back(p);
    }
    return state;
}

bool no_star(const Table& p) {
    for (int i = 1; i < singles; i += 2)
        if (p.f[i] != missing) return false;
    for (int i = singles; i < slots; ++i) {
        auto [u, v] = pairs[i - singles];
        if (((u | v) & 1) && p.f[i] != missing) return false;
    }
    return true;
}

Table attach(const Table& a, const Table& b, int y, int z) {
    // E に星がないので、相手の黒根に必ず星が必要。形の印は消える。
    if (y == E || z == E) return join(a, b);
    return combine(a, b, Kind(z));
}

Classes generate_external() {
    auto full = initial();
    auto fresh = full;
    for (int step = 0; step < 100; ++step) {
        Classes next;
        bool changed = false;
        for (auto [x, y, z] : productions()) {
            auto test = [&](const Table& a, const Table& b) {
                Table t = attach(a, b, y, z);
                if (!covered(full[z], t) && keep(next[z], t)) changed = true;
            };
            for (const auto& a : fresh[x]) for (const auto& b : full[y]) test(a, b);
            for (const auto& b : fresh[y]) for (const auto& a : full[x]) test(a, b);
        }
        if (!changed) return full;
        for (int k = 0; k <= E; ++k)
            for (const auto& t : next[k]) keep(full[k], t);
        fresh = std::move(next);
    }
    return full;
}

void verify_external(const Classes& full) {
    truncate_values = false;
    auto bases = initial();
    for (int k = 0; k <= E; ++k)
        for (const auto& t : bases[k]) assert(covered(full[k], t));
    for (const auto& p : full[E]) assert(no_star(p));
    long long checks = 0;
    for (auto [x, y, z] : productions()) {
        for (const auto& a : full[x]) for (const auto& b : full[y]) {
            Table t = attach(a, b, y, z);
            if (z == E) assert(no_star(t));
            assert(covered(full[z], t));
            ++checks;
        }
    }
    cout << "checks " << checks << '\n';
    auto inspect = [&](string label, int k, array<int, 3> guarantee) {
        array<int, 3> low{1000, 1000, 1000};
        int special = 1000;
        for (const auto& p : full[k]) {
            if (k == W && p.tag == "w") continue;
            for (int i = 0; i < 3; ++i)
                low[i] = min(low[i], margin(p, array{0, 1, -1}[i]));
            int u = max(p.f[slot("U*")], p.f[slot("UCU*")]);
            special = min(special, add(u, 10));
        }
        cout << label;
        for (int i = 0; i < 3; ++i) {
            assert(low[i] >= guarantee[i] && low[i] < 1000);
            cout << ' ' << low[i];
        }
        if (k == Z) {
            assert(special >= 4);
            cout << ' ' << special;
        }
        cout << '\n';
    };
    inspect("white", W, {1, 6, 8});
    inspect("black", Z, {4, 10, 16});
    inspect("external", E, {5, 5, 5});
}
}

int main() {
    make_rules();
    make_tags();
    white = vertex(2, -8);
    black = vertex(7, 2);
    white.tag = "w";
    black.tag = "b";
    const auto full = generate_external();
    cout << "tables";
    for (const auto& f : full) cout << ' ' << f.size();
    cout << endl;
    verify_external(full);
}
