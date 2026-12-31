// 白黒間が細分木と交互偶閉路の非交和の場合。C++20、外部入力なし。
#include "forest_tables.hpp"

namespace {
enum Extra { X = kinds, Y, all_types };
struct Row {
    Table base, end_empty;
    bool covers(const Row& other) const {
        return base.covers(other.base) && end_empty.covers(other.end_empty);
    }
};
using Classes = array<vector<Row>, all_types>;

Table force(Table p) {
    for (int i = 0; i < singles; i += 2) p.f[i] = p.f[i + 1];
    for (int i = singles; i < slots; ++i) {
        auto [u, v] = pairs[i - singles];
        int j = pair_slot(u | 1, v | 1);
        p.f[i] = j >= 0 ? p.f[j] : add(p.f[u], p.f[v]);
    }
    return p;
}

void improve(Table& p, const Table& q) {
    for (int i = 0; i < slots; ++i) p.f[i] = max(p.f[i], q.f[i]);
}

Table close_black(const Table& f, const Row& x) {
    assert(x.base.tag != "w");
    Table p = force(join(f, x.base));
    improve(p, join(f, x.end_empty));
    // 付属部分のない四閉路は切らずに使ってもよい。
    if (f.tag == "b" && x.base.tag == "w(b(w))") {
        auto put = [&](const string& w, int n) {
            int i = slot(w);
            p.f[i] = max(p.f[i], n);
            p.f[i + 1] = max(p.f[i + 1], n);
        };
        for (string s : {"D", "U", "DC", "DD", "UC", "UL", "DLC", "UCC", "UCD"})
            put(s, -2);
        for (string s : {"DL", "UCL"}) put(s, 8);
    }
    return p;
}

Table close_white(const Row& x, const Table& f) {
    assert(x.base.tag != "w");
    Table p = join(x.base, force(f));
    improve(p, join(x.end_empty, f));
    return p;
}

Row as_child(Table p) {
    // Z の親は常に黒。親側の表を作る際、子の終点の条件と形は要らない。
    drop_star(p);
    p.tag.clear();
    return {p, {}};
}

Row first_path() {
    return {white, force(white)};
}

struct Report {
    array<int, 4> low{1000, 1000, 1000, 1000};
    long long count = 0;
    void inspect(const Table& p) {
        ++count;
        for (int j = 0; j < 3; ++j)
            low[j] = min(low[j], margin(p, array{0, 1, -1}[j]));
        low[3] = min(low[3], add(max(p.f[slot("U*")], p.f[slot("UCU*")]), 10));
    }
    void check(const string& label, const vector<int>& target) const {
        assert(count > 0 && target.size() <= low.size());
        cout << label << ' ' << count;
        for (size_t j = 0; j < target.size(); ++j) {
            assert(low[j] >= target[j]);
            cout << ' ' << low[j];
        }
        cout << '\n';
    }
};
Report white_tree, black_tree, white_cycle, black_cycle;

// 両側の直積を走査する。探索中は少なくとも一方が新しい組だけ。
template<class Consume>
void products(const Classes& a, const Classes& b, Consume consume, bool verify = false) {
    for (auto [x, y, z] : grammar) {
        for (const auto& u : a[x]) for (const auto& v : b[y]) {
            Table p = combine(u.base, v.base, z);
            if (verify && z == Z) black_tree.inspect(p);
            consume(z, z == Z ? as_child(p) : Row{p, {}});
        }
    }
    for (const auto& f : a[F]) for (const auto& x : b[X]) {
        Row path{combine(f.base, x.base, B), join(f.base, x.end_empty)};
        consume(Y, path);
        if (x.base.tag != "w") {
            Table p = close_black(f.base, x);
            if (verify) black_cycle.inspect(p);
            consume(Z, as_child(p));
            if (verify) white_cycle.inspect(close_white(x, f.base));
        }
    }
}

template<class Consume>
void extend(const Classes& family, Consume consume) {
    for (const auto& y : family[Y]) {
        Row p{combine(white, y.base, W), join(white, y.end_empty)};
        consume(X, p);
    }
}

Classes generate_mixed() {
    Classes full;
    full[W] = {{white, {}}};
    full[F] = {{black, {}}};
    full[X] = {first_path()};
    Classes fresh = full;
    for (int step = 0; step < 120; ++step) {
        Classes next;
        bool changed = false;
        auto add_row = [&](int type, const Row& p) {
            if (!covered(full[type], p) && keep(next[type], p)) changed = true;
        };
        products(fresh, full, add_row);
        products(full, fresh, add_row);
        extend(fresh, add_row);
        if (!changed) return full;
        for (int i = 0; i < all_types; ++i)
            for (const auto& r : next[i]) keep(full[i], r);
        fresh = std::move(next);
    }
    return full;
}

void verify_mixed(const Classes& family) {
    truncate_values = false;
    long long checks = 0;
    auto test = [&](int type, const Row& p) {
        assert(covered(family[type], p));
        ++checks;
    };
    test(W, {white, {}});
    test(F, {black, {}});
    test(X, first_path());
    products(family, family, test, true);
    extend(family, test);
    for (const auto& p : family[W])
        if (p.base.tag != "w") white_tree.inspect(p.base);
    cout << "checks " << checks << '\n';
    white_tree.check("white tree", {1, 6, 4});
    black_tree.check("black tree", {4, 10, 16, 4});
    white_cycle.check("white cycle", {8, 12, 25});
    black_cycle.check("black cycle", {8, 8, 18, 6});
}
}

int main() {
    make_rules();
    make_tags();
    white = vertex(2, -8);
    black = vertex(7, 2);
    white.tag = "w";
    black.tag = "b";
    const auto family = generate_mixed();
    cout << "tables";
    for (const auto& f : family) cout << ' ' << f.size();
    cout << endl;
    verify_mixed(family);
}
