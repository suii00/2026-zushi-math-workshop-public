// 白黒間が森で各黒の白次数が二の場合。C++20、外部入力なし。
#include "forest_tables.hpp"

namespace {
Families generate() {
    Families family;
    family[W] = {white};
    family[F] = {black};
    Families fresh = family;
    for (int g = 0; g < 80; ++g) {
        Families next;
        bool found = false;
        for (auto [x, y, z] : grammar) {
            auto test = [&](const Table& a, const Table& b) {
                Table t = combine(a, b, z);
                if (!covered(family[z], t) && keep(next[z], t)) found = true;
            };
            for (const auto& a : fresh[x]) for (const auto& b : family[y]) test(a, b);
            for (const auto& b : fresh[y]) for (const auto& a : family[x]) test(a, b);
        }
        if (!found) return family;
        for (int i = 0; i < kinds; ++i)
            for (const auto& p : next[i]) keep(family[i], p);
        fresh = std::move(next);
    }
    return family;
}

void verify(const Families& family) {
    truncate_values = false;
    assert(covered(family[W], white) && covered(family[F], black));
    long long checks = 0;
    for (auto [x, y, z] : grammar) {
        for (const auto& a : family[x]) for (const auto& b : family[y]) {
            Table p = combine(a, b, z);
            assert(covered(family[z], p));
            ++checks;
        }
    }
    cout << "checks " << checks << '\n';
    for (int s : {0, 1, -1}) {
        cout << "margins " << s;
        for (auto z : {W, Z}) {
            int best = 1000;
            for (const auto& p : family[z]) {
                if (z == W && p.tag == "w") continue;
                best = min(best, margin(p, s));
            }
            if (z == W) assert(best >= (s == 0 ? 1 : s == 1 ? 6 : 8));
            if (z == Z) assert(best >= (s == 0 ? 4 : s == 1 ? 10 : 16));
            cout << ' ' << best;
        }
        cout << '\n';
    }
    int best = 1000;
    for (const auto& p : family[Z]) {
        int guarantee = max(p.f[slot("U*")], p.f[slot("UCU*")]);
        best = min(best, add(guarantee, 10));
    }
    assert(best >= 4);
    cout << "U* or UCU* " << best << endl;
}
}

int main() {
    make_rules();
    make_tags();
    white = vertex(2, -8);
    black = vertex(7, 2);
    white.tag = "w";
    black.tag = "b";
    cout << "rules " << rules.size() << ' ' << double_rules.size()
         << " tags " << tags.size() << endl;
    const auto family = generate();
    cout << "tables";
    for (const auto& f : family) cout << ' ' << f.size();
    cout << endl;
    verify(family);
}
