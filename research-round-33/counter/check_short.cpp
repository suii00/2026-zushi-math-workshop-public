// 問題13　独立数を絞った区間で、初手 D または U からの通常手を調べる。
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

#ifdef NDEBUG
#error "This check requires assertions."
#endif

namespace {
constexpr int limit = 21;
using Mask = std::uint32_t;
using Count = std::uint64_t;
constexpr Mask bit(int i) { return Mask{1} << i; }
constexpr Mask one(Mask x) { return x & -x; }
constexpr int first(Mask x) { return std::countr_zero(x); }

struct Edges {
    std::array<Mask, limit> row{};
    void add(int a, int b) {
        row[a] |= bit(b);
        row[b] |= bit(a);
    }
    bool independent(Mask p) const {
        for (Mask u = p; u; u -= one(u))
            if (row[first(u)] & p) return false;
        return true;
    }
};

struct Check {
    int n, lower, upper;
    Mask all;
    Edges edges, possible;
    std::vector<std::int8_t> alpha;
    std::vector<Mask> known;
    std::vector<unsigned char> scores;
    std::vector<Mask> masks;
    std::vector<unsigned char> visited;
    std::vector<Mask> seen;
    Mask goal = 0, fallback = 0;
    int fewest = 0;
    Count trees = 0, cases = 0, trials = 0, states = 0;
    int deepest = 0;

    Check(int size, int lo, int hi) :
        n(size), lower(lo), upper(hi), all(bit(size) - 1),
        alpha(bit(size), -1), scores(bit(size)), visited(bit(size)) {}

    int independence(Mask set) {
        if (!set) return 0;
        if (alpha[set] >= 0) return alpha[set];
        Mask rest = set ^ one(set), near = edges.row[first(set)] & rest;
        int best = 1 + independence(rest & ~near);
        if (std::popcount(near) > 1) best = std::max(best, independence(rest));
        known.push_back(set);
        return alpha[set] = static_cast<std::int8_t>(best);
    }

    // 既に得た終点のどれも保護していない a 点独立集合を一つ求める。
    Mask fresh(Mask rest, Mask picked, int need, int a) {
        for (Mask r : masks)
            if ((r & picked) == r && scores[r] >= a) return 0;
        if (!need) return picked;
        if (need > independence(rest)) return 0;
        Mask b = one(rest);
        rest ^= b;
        Mask found = fresh(rest & ~edges.row[first(b)], picked | b, need - 1, a);
        return found ? found : fresh(rest, picked, need, a);
    }

    bool record(Mask p, int score) {
        Mask protect = 0;
        int endpoints = 0;
        for (Mask t = p; t; t -= one(t)) {
            Mask v = possible.row[first(t)] & p;
            if (v) protect |= one(t);
            endpoints += std::popcount(v);
        }
        if (endpoints < fewest) {
            fewest = endpoints;
            fallback = p;
        }
        if (!scores[protect]) masks.push_back(protect);
        scores[protect] = static_cast<unsigned char>(std::max<int>(scores[protect], score));
        return !(protect & ~goal);
    }

    bool play(Mask p, int a, int bonus) {
        if (visited[p]) return false;
        ++states;
        visited[p] = 1;
        seen.push_back(p);
        int score = std::popcount(p) + bonus;
        if (edges.independent(p)) return score >= a && record(p, score);
        if (score <= a) return false;
        // 中点が目標外の跳躍を先に試す。
        for (int pass = 0; pass < 2; ++pass) {
            for (Mask v = p & (pass ? goal : ~goal); v; v -= one(v)) {
                Mask near = edges.row[first(v)];
                for (Mask w = near & ~p; w; w -= one(w))
                    for (Mask u = near & p; u; u -= one(u))
                        if (play(p ^ one(u) ^ one(v) ^ one(w), a, bonus)) return true;
            }
        }
        return false;
    }

    void clear_seen() {
        for (Mask p : seen) visited[p] = 0;
        seen.clear();
    }

    bool probe(int a) {
        ++trials;
        fallback = 0;
        fewest = limit * limit;
        Mask p = all ^ bit(0);
        clear_seen();
        for (Mask y = edges.row[0]; y; y -= one(y))
            if (play(p ^ one(y), a, n / 5 + 1)) return true;
        clear_seen();
        return play(p, a, n / 5);
    }

    void interval(Edges required, Edges optional, int bound, int depth) {
        ++cases;
        deepest = std::max(deepest, depth);
        edges = required;
        possible = optional;
        for (Mask p : known) alpha[p] = -1;
        known.clear();
        for (Mask r : masks) scores[r] = 0;
        masks.clear();
        for (int a = std::min(bound, independence(all)); a >= lower; --a) {
            while ((goal = fresh(all, 0, a, a))) {
                if (probe(a)) continue;
                // 終点を守れないときも、候補辺を一つは追加しなければならない。
                Mask p = fallback;
                if (!p || !fewest) {
                    std::cerr << "unresolved " << n << ' ' << a << ' ' << goal;
                    for (int i = 0; i < n; ++i)
                        std::cerr << ' ' << required.row[i] << '/' << optional.row[i];
                    std::cerr << std::endl;
                    std::abort();
                }
                for (Mask x = p; x; x -= one(x)) {
                    int v = first(x);
                    for (Mask y = optional.row[v] & p; y; y -= one(y)) {
                        int u = first(y);
                        optional.row[u] ^= bit(v);
                        optional.row[v] ^= bit(u);
                        Edges more = required;
                        more.add(u, v);
                        interval(more, optional, a, depth + 1);
                    }
                }
                return;
            }
        }
    }

    // 根付き木を先行順の深さ列の辞書式降順で列挙する。
    void run(int part, int parts) {
        std::array<int, limit> level{}, path{};
        std::array<Mask, limit> ancestors{};
        for (int i = 0; i < n; ++i) level[i] = i;
        Count ordinal = 0;
        for (;;) {
            if (int(ordinal % parts) == part) {
                Edges required, optional;
                for (int j = 1; j < n; ++j) {
                    assert(level[j] >= 1 && level[j] <= level[j - 1] + 1);
                    int parent = path[level[j] - 1];
                    path[level[j]] = j;
                    required.add(parent, j);
                    ancestors[j] = ancestors[parent] | bit(parent);
                    for (Mask v = ancestors[parent]; v; v -= one(v))
                        optional.add(j, first(v));
                }
                ++trees;
                interval(required, optional, upper, 0);
            }
            ++ordinal;
            int j = n - 1;
            while (j > 0 && level[j] == 1) --j;
            if (!j) break;
            int i = j - 1;
            while (level[i] != level[j] - 1) --i;
            for (int k = j; k < n; ++k) level[k] = level[k - (j - i)];
        }
        std::cout << n << ' ' << part << '/' << parts << ' ' << ordinal << ' '
                  << trees << ' ' << cases << ' ' << deepest << ' ' << trials
                  << ' ' << states << std::endl;
    }
};
}  // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string_view(argv[1]) == "small") {
        for (int n = 2; n <= 7; ++n) Check(n, 1, n).run(0, 1);
        return 0;
    }
    if (argc != 2 && argc != 3) return 2;
    int n = 0;
    for (int k : {17, 18, 19, 21})
        if (std::string_view(argv[1]) == std::to_string(k)) n = k;
    if (!n) return 2;
    int part = 0;
    if (argc == 3) {
        std::string_view s(argv[2]);
        if (s.size() != 1 || s[0] < '0' || s[0] > '7') return 2;
        part = s[0] - '0';
    }
    Check(n, n == 21 ? 12 : 10, 12 - (n < 19 ? 19 - n : 0)).run(part, argc == 3 ? 8 : 1);
}
