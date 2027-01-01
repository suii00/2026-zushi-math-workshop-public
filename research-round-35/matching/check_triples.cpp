// One star or three vertices per component of the white-black forest.
#include "../../research-round-34/matching/forest_tables.hpp"

namespace {
enum Type { White, One, Fixed, First, Many, Free, Complete, count_types };
constexpr int types = 4 * count_types;
constexpr array<array<Type, 3>, 10> actions{{
    {White, One, White}, {White, Many, White},
    {Fixed, White, First}, {First, White, Many}, {Many, White, Many},
    {Free, White, One}, {Free, Complete, Free}, {Fixed, Complete, Fixed},
    {One, White, Complete}, {Many, White, Complete}
}};

// Use a subset of the valid pairs of synchronizations. The single-word
// rules suffice whenever neither operand uses a stronger sum.
using Double = array<int, 7>;
array<vector<Double>, slots> on_left, on_right;

Table product(const Table& a, const Table& b) {
    Table p;
    for (auto [i, j, k] : rules)
        p.f[k] = max(p.f[k], add(a.f[i], b.f[j]));
    auto offer = [&](const Double& entry) {
        auto [i, j, s, u, v, t, k] = entry;
        int x = s < 0 ? add(a.f[i], a.f[j]) : a.f[s];
        int y = t < 0 ? add(b.f[u], b.f[v]) : b.f[t];
        int z = add(x, y);
        p.f[k] = max(p.f[k], k < singles ? half(z) : z);
    };
    for (int i = singles; i < slots; ++i) {
        auto [x, y] = pairs[i - singles];
        if (a.f[i] > add(a.f[x], a.f[y]))
            for (const auto& e : on_left[i]) offer(e);
        if (b.f[i] > add(b.f[x], b.f[y]))
            for (const auto& e : on_right[i]) offer(e);
    }
    for (int k = 0; k < singles; k += 2)
        p.f[k] = max(p.f[k], p.f[k+1]);
    auto sums_from_singles = [&] {
        for (int k = singles; k < slots; ++k) {
            auto [x, y] = pairs[k - singles];
            p.f[k] = max(p.f[k], add(p.f[x], p.f[y]));
        }
    };
    sums_from_singles();
    int residue = (a.tag.at(0) - '0' + b.tag.at(0) - '0') % 5;
    p.tag = to_string(residue);
    for (int k = 0; k < slots; ++k) {
        int mult = k < singles ? 1 : 2;
        if (truncate_values)
            p.f[k] = p.f[k] < -36 * mult ? missing : min(p.f[k], 18 * mult);
        if (p.f[k] != missing)
            p.f[k] += ((2 * mult * residue - p.f[k]) % 10 + 10) % 10;
    }
    sums_from_singles();
    return p;
}

struct Row {
    Table paid, free_one;
    bool covers(const Row& t) const {
        return free_one.covers(t.free_one) && paid.covers(t.paid);
    }
};
using Tables = array<array<vector<Row>, 5>, types>;

Tables initial() {
    Tables t;
    auto base = [&](int k, Table x, Table y) {
        x.tag = y.tag = "1";
        t[k][1].push_back({x, y});
    };
    for (auto [k, a, b] : {array<int, 3>{White, 2, -8},
                           {Fixed, missing, 2}, {Free, 12, 2}})
        base(k, vertex(a, b), vertex(a, b));
    base(Free + count_types, vertex(-8, 2), vertex(12, 2));
    // A star spends the entire allowance for its component.
    base(Free + 3 * count_types, vertex(-8, 2), vertex(-8, 2));
    return t;
}

Row combine(const Row& a, const Row& b, int u, int v) {
    // A black-black link is passed as v = 0. The child allowance
    // is settled before this call, so only b.free_one is used.
    if (v == 0) {
        Table y = product(a.free_one, b.free_one);
        return {u == 1 || u == 2 ? product(a.paid, b.free_one) : y, y};
    }
    if (u == 0) {
        Table y = product(a.free_one, b.free_one);
        return {v == 3 ? y : product(a.free_one, b.paid), y};
    }
    assert(u + v <= 3);
    Table y = product(a.free_one, b.paid);
    Table q = product(a.paid, b.free_one);
    for (int k = 0; k < slots; ++k) y.f[k] = max(y.f[k], q.f[k]);
    return {u + v == 3 ? y : product(a.paid, b.paid), y};
}

template<class Insert>
void step(const Tables& left, const Tables& right, Insert insert) {
    for (auto [l, r, out] : actions) {
        for (int u = 0; u <= 3; ++u) for (int v = 0; v <= 3; ++v) {
            int child = r == Complete ? 0 : v;
            if (u + child > 3) continue;
            for (const auto& a_rows : left[l + u * count_types])
                for (const auto& b_rows : right[r + v * count_types])
                    for (const auto& a : a_rows) for (const auto& b : b_rows) {
                        Row p = combine(a, b, u, child);
                        insert(out + (u + child) * count_types, p.free_one.tag.at(0) - '0', p);
                    }
        }
    }
}

Tables generate() {
    Tables t = initial(), fresh = t;
    for (int k = 0; k < 70; ++k) {
        Tables next;
        auto save = [&](int c, int residue, const Row& p) {
            if (c % count_types == Complete || c % count_types == White)
                assert(margin(p.free_one, 0) >= 0);
            if (!covered(t[c][residue], p)) keep(next[c][residue], p);
        };
        step(t, fresh, save);
        step(fresh, t, save);
        bool changed = false;
        for (int i = 0; i < types; ++i)
            for (int j = 0; j < 5; ++j)
                for (const auto& p : next[i][j]) changed |= keep(t[i][j], p);
        cout << "generation " << k + 1 << endl;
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
        size_t count = 0;
        for (int r = 0; r < 5; ++r) {
            const auto& bucket = t[i][r];
            count += bucket.size();
            for (const auto& p : base[i][r]) assert(covered(bucket, p));
            for (const auto& p : bucket) for (const auto& q : {p.free_one, p.paid}) {
                assert(q.tag == to_string(r));
                for (int k = 0; k < slots; ++k) if (q.f[k] != missing) {
                    int mult = k < singles ? 1 : 2;
                    assert(-36 * mult <= q.f[k] && q.f[k] <= 27 * mult);
                    assert((q.f[k] - 2 * mult * r) % 10 == 0);
                }
            }
        }
        cout << " " << count;
    }
    cout << endl;
    long long checks = 0;
    step(t, t, [&](int c, int residue, const Row& p) {
        assert(covered(t[c][residue], p));
        ++checks;
    });
    cout << "products " << checks << endl;
    for (int u = 0; u <= 3; ++u) {
        for (Type root : {White, Complete}) {
            int m = 1000;
            for (const auto& rows : t[root + u * count_types])
                for (const auto& p : rows) m = min(m, margin(p.free_one, 0));
            assert(0 <= m && m < 1000);
            cout << (root == White ? "white " : "black ") << u << " " << m << "\n";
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
    for (const auto& e : double_rules) {
        if (e[2] >= singles) on_left[e[2]].push_back(e);
        if (e[5] >= singles) on_right[e[5]].push_back(e);
    }
    verify(generate());
}
