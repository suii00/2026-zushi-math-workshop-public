// 白黒間の森の各成分で黒い指定点を一つまで許す。C++20、入力なし。
#include "../../research-round-34/matching/forest_tables.hpp"

namespace {
enum Type { White, One, Fixed, First, Many, Free, Complete, count_types };
constexpr int types = 2 * count_types;
using Tables = array<Family, types>;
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
    t[Free + count_types] = {vertex(-8, 2)};
    for (auto& rows : t)
        for (auto& p : rows) p.tag = "1";
    return t;
}

// n modulo five is part of the type. A score is 2n modulo ten.
Table product(const Table& a, const Table& b) {
    Table p = join(a, b);
    int residue = (a.tag.at(0) - '0' + b.tag.at(0) - '0') % 5;
    p.tag = to_string(residue);
    for (int k = 0; k < slots; ++k) {
        if (p.f[k] == missing) continue;
        int target = (k < singles ? 2 : 4) * residue;
        p.f[k] += ((target - p.f[k]) % 10 + 10) % 10;
    }
    for (int k = singles; k < slots; ++k) {
        auto [x, y] = pairs[k - singles];
        p.f[k] = max(p.f[k], add(p.f[x], p.f[y]));
    }
    return p;
}

template<class Insert>
void step(const Tables& left, const Tables& right, Insert insert) {
    for (auto [l, r, out] : actions)
        for (auto [u, v] : {pair(0, 0), pair(1, 0), pair(0, 1), pair(1, 1)}) {
            // Exactly the steps with a Complete child attach a black-black edge.
            int marked = u + (r == Complete ? 0 : v);
            if (marked > 1) continue;
            for (const auto& a : left[l + u * count_types])
                for (const auto& b : right[r + v * count_types])
                    insert(out + marked * count_types, product(a, b));
        }
}

Tables generate() {
    Tables t = initial(), fresh = t;
    for (int k = 0; k < 60; ++k) {
        Tables next;
        auto save = [&](int c, const Table& p) {
            if (!covered(t[c], p)) keep(next[c], p);
        };
        step(t, fresh, save);
        step(fresh, t, save);
        bool changed = false;
        for (int i = 0; i < types; ++i)
            for (const auto& p : next[i]) changed |= keep(t[i], p);
        if (!changed) return t;
        fresh = std::move(next);
    }
    assert(false);
    return {};
}

void verify(const Tables& t) {
    truncate_values = false;
    const auto base = initial();
    cout << "tables";
    for (int i = 0; i < types; ++i) {
        cout << " " << t[i].size();
        for (const auto& p : base[i]) assert(covered(t[i], p));
        for (const auto& p : t[i]) {
            assert(p.tag.size() == 1 && p.tag[0] >= '0' && p.tag[0] <= '4');
            for (int k = 0; k < slots; ++k) if (p.f[k] != missing) {
                int mult = k < singles ? 1 : 2;
                assert(-36 * mult <= p.f[k] && p.f[k] <= 27 * mult);
                assert((p.f[k] - 2 * mult * (p.tag[0] - '0')) % 10 == 0);
            }
        }
    }
    cout << "\n";
    long long checks = 0;
    step(t, t, [&](int c, const Table& p) {
        assert(covered(t[c], p));
        ++checks;
    });
    cout << "products " << checks << "\n";
    for (int marked : {0, 1}) {
        for (Type root : {White, Complete}) {
            const auto& rows = t[root + marked * count_types];
            int m = 1000;
            for (const auto& p : rows) m = min(m, margin(p, 0));
            assert(!rows.empty() && m >= 0);
            cout << (root == White ? "white " : "black ") << marked << " " << m << "\n";
        }
    }
}
}  // namespace

int main() {
    make_rules();
#ifdef REVERSE_RULES
    reverse(rules.begin(), rules.end());
    reverse(double_rules.begin(), double_rules.end());
#endif
    verify(generate());
}
