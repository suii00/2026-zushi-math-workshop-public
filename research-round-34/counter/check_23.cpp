// 問題13　23点の五倍評価。22点の区間被覆に根回避による目標の除外と、
// 初手 U、D ごとの残り手数を使う訪問記録を追加した。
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
constexpr int max_n = 23;
constexpr M bit(int i) { return M{1} << i; }
constexpr M low(M p) { return p & -p; }
constexpr int index_of(M p) { return std::countr_zero(p); }
void increment(Count& x) {
    assert(x != std::numeric_limits<Count>::max());
    ++x;
}

struct Graph {
    std::array<M, max_n> row{};
    void edge(int i, int j) {
        row[i] |= bit(j);
        row[j] |= bit(i);
    }

    // 実際に選んだ頂点素な辺の本数。一般のグラフでは下界だけを使う。
    int packing(M available) const {
        int count = 0;
        while (available) {
            M b = std::bit_floor(available);
            available ^= b;
            if (M near = row[index_of(b)] & available) {
                available ^= low(near);
                ++count;
            }
        }
        return count;
    }
};

struct Checker {
    int n;
    M full;
    bool allow_uc;
    Graph required, optional;
    // 連続する6点ずつの集合の近傍を用意する。
    std::array<std::array<M, 64>, 4> neighbours{};
    std::vector<std::int8_t> memo;
    std::vector<M> keys;
    std::vector<unsigned char> protected_sets;
    using Tag = unsigned char;
    std::vector<Tag> done;
    Tag epoch = 0;
    std::array<std::vector<M>, max_n> endings;

    M goal = 0, fallback = 0;
    int fewest = 0;
    Count trees = 0, intervals = 0, skipped = 0, trials = 0, states = 0;
    int depth_max = 0;

    explicit Checker(int size, bool uc): n(size), full(bit(n) - 1), allow_uc(uc),
        memo(bit(n), -1), protected_sets(bit(n)), done(bit(n)) {}

    void prepare() {
        for (int j = 0; j < n; ++j) {
            auto& a = neighbours[j / 6];
            M b = bit(j % 6);
            for (M i = 0; i < b; ++i) a[b | i] = a[i] | required.row[j];
        }
    }
    M around(M p) const {
        return neighbours[0][p & 63] | neighbours[1][(p >> 6) & 63] |
               neighbours[2][(p >> 12) & 63] | neighbours[3][p >> 18];
    }

    int alpha(M p) {
        if (!p) return 0;
        if (memo[p] >= 0) return memo[p];
        M b = std::bit_floor(p), near = required.row[index_of(b)] & p;
        int a = 1 + alpha(p & ~(b | near));
        if (std::popcount(near) >= 2) a = std::max(a, alpha(p ^ b));
        keys.push_back(p);
        return memo[p] = static_cast<std::int8_t>(a);
    }

    bool mandatory = false;
    // まだ保護されていない目標を一つ探す。点は小さい番号から選ぶため、
    // 新しい包含が起きるなら、今取った点は記録内の最大番号である。
    M fresh(M available, M picked, int need) {
        if (!need) return picked;
        if (alpha(available) < need) return 0;
        M b = low(available);
        available ^= b;
        int v = index_of(b);
        bool covered = false;
        for (M r: endings[v]) {
            if (!(r & ~(picked | b))) {
                covered = true;
                break;
            }
        }
        if (!covered) {
            M f = fresh(available & ~required.row[v], picked | b, need - 1);
            if (f) return f;
        }
        if (b == 1 && mandatory) return 0;
        return fresh(available, picked, need);
    }

    bool record(M p) {
        M protect = 0;
        int count = 0;
        for (M s = p; s; s -= low(s)) {
            M near = optional.row[index_of(s)] & p;
            if (near) protect |= low(s);
            count += std::popcount(near);
        }
        if (count < fewest) {
            fewest = count;
            fallback = p;
        }
        if (!protected_sets[protect]) {
            protected_sets[protect] = 1;
            if (protect) endings[index_of(std::bit_floor(protect))].push_back(protect);
        }
        return !(protect & ~goal);
    }

    // 初手後は O だけを許す。budget はこれから使える手数。
    // 同じ a と配置 p なら初手 U の残り手数は D より一多い。U は epoch + 2、
    // D は epoch + 1 で調べ終えたことを記す。成功で早く戻る祖先には書かない。
    bool play(M p, int budget, Tag tag) {
        if (done[p] >= tag) return false;
        increment(states);
        M active = around(p) & p;
        bool found = false;
        if (!active) {
            found = record(p);
        } else if (budget > 0) {
            M mids = active & around(full ^ p);
            for (int pass = 0; pass < 2; ++pass) {
                M choices = mids & (pass ? goal : ~goal);
                while (choices) {
                    M middle = pass ? std::bit_floor(choices) : low(choices);
                    choices ^= middle;
                    M near = required.row[index_of(middle)];
                    for (M h = near & ~p; h; h -= low(h))
                        for (M s = near & p; s; s -= low(s))
                            if (play(p ^ low(s) ^ middle ^ low(h), budget - 1, tag))
                                return true;
                }
            }
        }
        done[p] = tag;
        return found;
    }

    bool probe(int a) {
        increment(trials);
        M p = full ^ 1;
        int left = n + n / 5 - a - 1;
        assert(left >= 0);
        for (M y = required.row[0]; y; y -= low(y))
            if (play(p ^ low(y), left, epoch + 2)) return true;
        if (play(p, left, epoch + 1)) return true;
        // U(根,y) の直後、無料の C で根に戻すと y 一穴になる。
        // D と同じ一手・一穴なので以後の予算と訪問タグは共通。
        if (allow_uc) {
            for (M y = required.row[0]; y; y -= low(y))
                if (play(full ^ low(y), left, epoch + 1)) return true;
        }
        return false;
    }

    void interval(Graph base, Graph extra, int upper, int depth) {
        increment(intervals);
        depth_max = std::max(depth, depth_max);
        required = base;
        optional = extra;
        for (M p: keys) memo[p] = -1;
        keys.clear();
        upper = std::min(upper, alpha(full));
        int lower = n == 23 ? 12 : 1;
        if (n == 23 && upper == 14 && base.packing(full) >= 9) {
            increment(skipped);
            upper = 13;
        }
        if (upper < lower) return;
        prepare();
        for (auto& list: endings) {
            for (M r: list) protected_sets[r] = 0;
            list.clear();
        }
        protected_sets[0] = 0;
        for (int a = upper; a >= lower; --a) {
            if (epoch > std::numeric_limits<Tag>::max() - 4) {
                epoch = 0;
                std::fill(done.begin(), done.end(), 0);
            } else epoch += 2;
            fallback = 0;
            fewest = max_n * max_n;
            // これらの条件で反例があれば、すべての最大独立集合が根を含む。
            mandatory = n == 23 && (a == 14 || (a == 13 && base.packing(full ^ 1U) >= 9));
            while (!protected_sets[0] && (goal = fresh(full, 0, a))) {
                if (probe(a)) continue;
                M p = fallback;
                if (!p || !fewest) {
                    std::cerr << "unresolved " << n << ' ' << a << ' ' << goal;
                    for (int i = 0; i < n; ++i)
                        std::cerr << ' ' << base.row[i] << '/' << extra.row[i];
                    std::cerr << std::endl;
                    std::abort();
                }
                // 親の終点 p の候補辺を初めて追加する場所で区間を分ける。
                // 再帰の後はローカル変数だけを使う。
                int count = 0;
                for (M s = p; s; s -= low(s)) {
                    int i = index_of(s);
                    for (M t = extra.row[i] & p; t; t -= low(t)) {
                        int j = index_of(t);
                        extra.row[i] ^= bit(j);
                        extra.row[j] ^= bit(i);
                        Graph child = base;
                        child.edge(i, j);
                        ++count;
                        interval(child, extra, a, depth + 1);
                    }
                }
                assert(count > 0);
                return;
            }
        }
    }

    // 根付き木の先行順の深さ列。第33巡 Short.md 第2節と同じ番号を使う。
    void run(int part, int parts) {
        std::array<int, max_n> levels{}, path{};
        std::array<M, max_n> ancestors{};
        for (int i = 0; i < n; ++i) levels[i] = i;
        Count number = 0;
        for (;;) {
            if (int(number % parts) == part) {
                Graph base, extra;
                for (int j = 1; j < n; ++j) {
                    assert(levels[j] >= 1 && levels[j] <= levels[j - 1] + 1);
                    int i = path[levels[j] - 1];
                    path[levels[j]] = j;
                    base.edge(i, j);
                    ancestors[j] = ancestors[i] | bit(i);
                    for (M s = ancestors[i]; s; s -= low(s)) extra.edge(j, index_of(s));
                }
                increment(trees);
                interval(base, extra, n == 23 ? 14 : n, 0);
            }
            increment(number);
            int j = n - 1;
            while (j && levels[j] == 1) --j;
            if (!j) break;
            int i = j - 1;
            while (levels[i] != levels[j] - 1) --i;
            for (int k = j; k < n; ++k) levels[k] = levels[k - (j - i)];
        }
        assert(trees == number / parts + (number % parts > Count(part)));
        if (n == 23) assert(number == 268282855);
        std::cout << n << ' ' << part << '/' << parts << (allow_uc ? "+UC " : " ")
                  << number << ' '
                  << trees << ' ' << intervals << ' ' << skipped << ' '
                  << depth_max << ' ' << trials << ' ' << states << std::endl;
    }
};
}

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) return 2;
    bool uc = argc == 3;
    if (uc && std::string_view(argv[2]) != "uc") return 2;
    std::string_view arg(argv[1]);
    if (arg == "small") {
        for (int n = 2; n <= 7; ++n) Checker(n, uc).run(0, 1);
        return 0;
    }
    if (arg == "pilot") {
        Checker(23, uc).run(0, 32768);
        return 0;
    }
    int part = -1;
    auto end = arg.data() + arg.size();
    auto parsed = std::from_chars(arg.data(), end, part);
    if (parsed.ec != std::errc{} || parsed.ptr != end || part < 0 || part >= 1024) return 2;
    Checker(23, uc).run(part, 1024);
}
