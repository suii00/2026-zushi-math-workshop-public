// 問題13。白い隣点が三つ以上の黒を空にする。C++20、外部入力なし。
#include "forest_tables.hpp"

namespace {
enum Type { White, One, Fixed, First, Many, Free, Complete, count_types };
using Tables = array<Family, count_types>;
constexpr array<array<Type, 3>, 10> actions{{
    {White, One, White}, {White, Many, White},
    {Fixed, White, First}, {First, White, Many}, {Many, White, Many},
    {Free, White, One}, {Free, Complete, Free}, {Fixed, Complete, Fixed},
    {One, White, Complete}, {Many, White, Complete}
}};

Tables initial() {
    Tables t;
    t[White] = {vertex(2, -8)};
    t[Fixed] = {vertex(missing, 2)};
    t[Free] = {vertex(12, 2)};
    return t;
}

Tables generate() {
    Tables t = initial(), fresh = t;
    for (int k = 0; k < 60; ++k) {
        Tables next;
        auto work = [&](const Tables& x, const Tables& y) {
            for (auto [i, j, o] : actions)
                for (const auto& a : x[i])
                    for (const auto& b : y[j]) {
                        auto p = join(a, b);
                        if (!covered(t[o], p)) keep(next[o], p);
                    }
        };
        work(t, fresh);
        work(fresh, t);
        bool changed = false;
        for (int i = 0; i < count_types; ++i)
            for (const auto& p : next[i]) changed |= keep(t[i], p);
        if (!changed) return t;
        fresh = std::move(next);
    }
    assert(false);
    return {};
}

void verify(const Tables& t) {
    truncate_values = false;
    const Tables base = initial();
    cout << "tables";
    for (int i = 0; i < count_types; ++i) {
        cout << " " << t[i].size();
        for (const auto& p : base[i]) assert(covered(t[i], p));
    }
    cout << "\n";
    long long checks = 0;
    for (auto [i, j, o] : actions)
        for (const auto& a : t[i])
            for (const auto& b : t[j]) {
                assert(covered(t[o], join(a, b)));
                ++checks;
            }
    cout << "checks " << checks << "\n";
    for (Type root : {White, Complete}) {
        int m = 1000;
        for (const auto& p : t[root]) m = min(m, margin(p, 0));
        assert(!t[root].empty() && m >= (root == White ? 2 : 4));
        cout << (root == White ? "white " : "black ") << m << "\n";
    }
}
}  // namespace

int main() {
    make_rules();
    verify(generate());
}
