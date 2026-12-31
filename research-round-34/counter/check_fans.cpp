// 問題13　巡回八組と二価格の局所検査。外部ライブラリ不要。
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string_view>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required."
#endif

namespace {
using M = std::uint32_t;
using Count = std::uint64_t;
constexpr int limit = 16;
constexpr M bit(int i) { return M{1} << i; }
constexpr M low(M p) { return p & -p; }
constexpr int idx(M p) { return std::countr_zero(p); }
void increment(Count& v) {
    assert(v != std::numeric_limits<Count>::max());
    ++v;
}

struct Graph {
    std::array<M, limit> row{};
    void edge(int i, int j) {
        row[i] |= bit(j);
        row[j] |= bit(i);
    }
};

// 木は根の直下の部分木の番号を小さい順に並べて記録する。
struct Tree {
    int n, k = 0;
    std::array<int, limit - 1> sons{};
};
struct Catalog {
    std::vector<Tree> trees;
    std::array<int, limit + 2> start{};
    explicit Catalog(int n) {
        for (int h = 1; h <= n; ++h) {
            start[h] = int(trees.size());
            Tree tree{h};
            append(tree, 0, h - 1);
        }
        start[n + 1] = int(trees.size());
    }
    void append(Tree& t, int lo, int left) {
        if (!left) {
            trees.push_back(t);
            return;
        }
        for (int i = lo; i < start[t.n] && trees[i].n <= left; ++i) {
            assert(t.k < limit - 1);
            t.sons[t.k++] = i;
            append(t, i, left - trees[i].n);
            --t.k;
        }
    }
    void expand(int id, int& cursor, Graph& e, Graph& p, M ancestors = 0) const {
        int root = cursor++;
        const auto& t = trees[id];
        for (int i = 0; i < t.k; ++i) {
            e.edge(root, cursor);
            for (M a = ancestors; a; a -= low(a)) p.edge(idx(a), cursor);
            expand(t.sons[i], cursor, e, p, ancestors | bit(root));
        }
        assert(cursor - root == t.n);
    }
};

constexpr std::array<std::string_view, 11> words{
    "D", "UC", "UL", "U", "UCU", "DL", "UCUC", "UCD", "DC", "UCL", "UCC"
};
using Group = std::vector<int>;
const std::array<Group, 8> rows{{
    {1, 0}, {2}, {4, 5}, {1, 5, 3}, {6, 0, 0},
    {7, 8, 3}, {9, 0, 3}, {10, 0, 3, 0}
}};

// 例外は指定根を固定し、辺と非辺を含めて照合する。
bool exception(const Graph& e, int n, int a, bool chord) {
    if (!((n == 5 && a == 3 && chord) || (n == 15 && a == 9))) return false;
    Graph expected;
    for (int j = 0; j < n; j += 5) {
        expected.edge(j, j + 1);
        expected.edge(j + 1, j + 2);
        expected.edge(j + 1, j + 3);
        expected.edge(j + 3, j + 4);
        if (j || chord) expected.edge(j + 2, j + 4);
        if (j) expected.edge(4, j);
    }
    std::array<int, limit> image{};
    auto match = [&](auto&& self, int i, M unused) -> bool {
        if (i == n) return true;
        for (M s = unused; s; s -= low(s)) {
            int j = idx(s);
            if (std::popcount(expected.row[i]) != std::popcount(e.row[j])) continue;
            bool same = true;
            for (int l = 0; l < i; ++l) {
                if (bool(expected.row[i] & bit(l)) != bool(e.row[j] & bit(image[l])))
                    same = false;
            }
            image[i] = j;
            if (same && self(self, i + 1, unused ^ bit(j))) return true;
        }
        return false;
    };
    return match(match, 1, bit(n) - 2);
}

struct Term {
    M mask;
    int g, risk;
};
struct Word {
    bool ready = false;
    std::vector<M> states;
    std::vector<Term> ends, view;
};

struct Checker {
    const int n;
    const M full;
    Graph required, optional;
    std::array<std::array<M, 256>, 2> near{};
    std::vector<std::int8_t> memo;
    std::vector<M> keys;
    std::array<std::vector<M>, limit> covered;
    std::array<Word, words.size()> data;
    std::vector<unsigned> seen;
    unsigned pass = 0;
    std::vector<int> slot;
    Count intervals = 0, goals = 0, visits = 0, square = 0, two = 0, three = 0;
    int deepest = 0;

    explicit Checker(int size): n(size), full(bit(n) - 1),
        memo(bit(n), -1), seen(bit(n)), slot(bit(n), -1) {}

    int alpha(M p) {
        if (!p) return 0;
        if (memo[p] >= 0) return memo[p];
        M b = low(p), adj = required.row[idx(b)] & p;
        int v = 1 + alpha(p & ~(b | adj));
        if (std::popcount(adj) > 1) v = std::max(v, alpha(p ^ b));
        keys.push_back(p);
        return memo[p] = static_cast<std::int8_t>(v);
    }

    M fresh(M available, M picked, int need) {
        if (!need) return picked;
        if (alpha(available) < need) return 0;
        M b = low(available);
        available ^= b;
        bool skip = false;
        for (M mask: covered[idx(b)]) {
            if (!(mask & ~(picked | b))) {
                skip = true;
                break;
            }
        }
        if (!skip) {
            M p = fresh(available & ~required.row[idx(b)], picked | b, need - 1);
            if (p) return p;
        }
        return fresh(available, picked, need);
    }

    M around(M p) const {
        return near[0][p & 255] | near[1][p >> 8];
    }
    // 外部語が同じ配置を重複なく記録する。終点では R が同じなら
    // 最大の駒数だけ残す。risk は終点内部の候補辺数の二倍。
    void close(Word& out, M p) {
        if (seen[p] == pass) return;
        seen[p] = pass;
        increment(visits);
        out.states.push_back(p);
        M active = p & around(p);
        if (!active) {
            M r = 0;
            int risk = 0;
            for (M s = p; s; s -= low(s)) {
                M y = optional.row[idx(s)] & p;
                if (y) r |= low(s);
                risk += std::popcount(y);
            }
            int& j = slot[r];
            int g = std::popcount(p);
            if (j < 0) {
                j = int(out.ends.size());
                out.ends.push_back({r, g, risk});
            } else {
                out.ends[j].g = std::max(out.ends[j].g, g);
            }
            return;
        }
        for (M m = active & around(full ^ p); m; m -= low(m)) {
            M neighbours = required.row[idx(m)];
            for (M h = neighbours & ~p; h; h -= low(h))
                for (M s = neighbours & p; s; s -= low(s))
                    close(out, p ^ low(m) ^ low(h) ^ low(s));
        }
    }
    void generate(int i) {
        Word& out = data[i];
        if (out.ready) return;
        std::string_view w = words[i];
        auto it = std::find(words.begin(), words.end(), w.substr(0, w.size() - 1));
        int parent = int(it - words.begin());
        if (w.size() > 1) {
            assert(it != words.end());
            generate(parent);
        }
        if (!++pass) {
            std::fill(seen.begin(), seen.end(), 0);
            ++pass;
        }
        out.states.clear();
        out.ends.clear();
        auto extend = [&](M p) {
            char c = w.back();
            if (c == 'C') {
                if (!(p & 1)) close(out, p | 1);
            } else if (p & 1) {
                if (c == 'D') close(out, p ^ 1);
                else {
                    assert(c == 'L' || c == 'U');
                    for (M y = required.row[0] & (c == 'U' ? p : ~p); y; y -= low(y))
                        close(out, p ^ 1 ^ low(y));
                }
            }
        };
        if (w.size() == 1) extend(full);
        else for (M p: data[parent].states) extend(p);
        for (Term t: out.ends) slot[t.mask] = -1;
        out.ready = true;
    }

    // 終点を使えるものに限り、駒数が多く候補辺数が少ないものを優先する。
    void prepare(int i, M allowed) {
        generate(i);
        auto& w = data[i];
        w.view.clear();
        constexpr int big = limit * limit;
        std::array<Term, limit + 1> by_g{};
        for (auto& t: by_g) t.risk = big;
        for (Term t: w.ends)
            if (!(t.mask & ~allowed) && t.risk < by_g[t.g].risk) by_g[t.g] = t;
        int least = big;
        for (int g = n; g >= 0; --g) {
            if (by_g[g].risk < least) {
                least = by_g[g].risk;
                w.view.push_back(by_g[g]);
            }
        }
    }
    using Masks = std::array<M, 4>;
    static constexpr int none = 4 * limit * limit;
    int best = none;
    Masks chosen{};
    void choose(const Group& row, std::size_t j, int a, int score, int risk, Masks picked) {
        if (risk >= best) return;
        if (j == row.size()) {
            if (score > 0) {
                best = risk;
                chosen = picked;
            }
            return;
        }
        for (Term t: data[row[j]].view) {
            picked[j] = t.mask;
            choose(row, j + 1, a, score + n + 5 * (t.g - a), risk + t.risk, picked);
        }
    }
    // 見つかれば一行でよい。なければ全行から分岐に使う組を選ぶ。
    void search(int a, M allowed) {
        best = none;
        std::array<bool, words.size()> done{};
        for (const auto& row: rows) {
            for (int i: row) if (!done[i]) {
                prepare(i, allowed);
                done[i] = true;
            }
            choose(row, 0, a, 0, 0, {});
            if (allowed != full && best < none) return;
        }
    }
    void interval(Graph e, Graph p, int upper, int depth) {
        increment(intervals);
        deepest = std::max(deepest, depth);
        required = e;
        optional = p;
        for (M q: keys) memo[q] = -1;
        keys.clear();
        for (auto& v: covered) v.clear();
        for (auto& w: data) w.ready = false;
        for (int j = 0; j < n; ++j) {
            auto& table = near[j / 8];
            M b = bit(j % 8);
            for (M k = 0; k < b; ++k) table[b | k] = table[k] | e.row[j];
        }
        for (int a = std::min(upper, alpha(full)); a > 0; --a) {
            while (M goal = fresh(full, 0, a)) {
                increment(goals);
                search(a, goal);
                if (best < none) {
                    M mask = 0;
                    for (M r: chosen) mask |= r;
                    assert(!(mask & ~goal));
                    if (!mask) return;
                    covered[idx(std::bit_floor(mask))].push_back(mask);
                    continue;
                }
                search(a, full);
                if (best == none) {
                    if (alpha(full) != a) std::exit(3);
                    if (exception(e, n, a, false)) increment(two);
                    else if (exception(e, n, a, true)) increment(n == 5 ? square : three);
                    else {
                        std::cerr << "unresolved " << n << ' ' << a;
                        for (int i = 0; i < n; ++i) std::cerr << ' ' << e.row[i];
                        std::cerr << std::endl;
                        std::exit(4);
                    }
                    chosen = {full, 0, 0, 0};
                } else {
                    assert(best > 0);
                }
                // 再帰が親の探索用記録を上書きする。以後は局所変数だけ使う。
                Masks split = chosen;
                for (M r: split) for (M s = r; s; s -= low(s)) {
                    int i = idx(s);
                    for (M t = p.row[i] & r; t; t -= low(t)) {
                        int j = idx(t);
                        p.row[i] ^= bit(j);
                        p.row[j] ^= bit(i);
                        Graph child = e;
                        child.edge(i, j);
                        interval(child, p, a, depth + 1);
                    }
                }
                return;
            }
        }
    }
    void run(const Catalog& list) {
        for (int i = list.start[n]; i < list.start[n + 1]; ++i) {
            Graph e, p;
            int cursor = 0;
            list.expand(i, cursor, e, p);
            assert(cursor == n);
            interval(e, p, n, 0);
        }
        assert(square == Count(n == 5));
        assert(two == Count(n == 15) && three == Count(n == 15));
        std::cout << n << ' ' << list.start[n + 1] - list.start[n] << ' '
                  << intervals << ' ' << deepest << ' ' << goals << ' ' << visits << ' '
                  << square << ' ' << two << ' ' << three << std::endl;
    }
};
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::string_view arg(argv[1]);
    int first = 2, last = 12;
    if (arg != "small") {
        auto end = arg.data() + arg.size();
        auto parsed = std::from_chars(arg.data(), end, last);
        if (parsed.ec != std::errc{} || parsed.ptr != end || last < 2 || last > limit) return 2;
        first = last;
    }
    for (const auto& row: rows) assert(!row.empty() && row.size() <= 4);
    Catalog list(last);
    for (int n = first; n <= last; ++n) Checker(n).run(list);
}
