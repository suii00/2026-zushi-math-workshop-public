// Price.md 第3節。接点以外の配置と、直前に接点を埋めたかを調べる。
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <utility>

#ifdef NDEBUG
#error "Assertions are required."
#endif

namespace {
using namespace std;
using Bits = uint64_t;
constexpr Bits core = 255;
constexpr array<int, 8> threshold{0, 1, 2, 2, 2, 1, 2, 2};
Bits bit(int i) { return Bits(1) << i; }
Bits low(Bits s) { return s & -s; }

// 0..7 は骨格。8i,...,8i+7 は i の葉。
// この配列は中点になり得る点についてのみ持つ。
array<Bits, 8> neighbors() {
    array<Bits, 8> adj{};
    for (auto [i, j] : array<pair<int, int>, 7>{{
        {0, 1}, {0, 4}, {1, 2}, {1, 3}, {4, 5}, {5, 6}, {5, 7}
    }}) {
        adj[i] |= bit(j);
        adj[j] |= bit(i);
    }
    for (int i = 1; i <= 7; ++i) adj[i] |= core << (8 * i);
    return adj;
}

bool accept(const array<Bits, 8>& adj, Bits s) {
    for (int i = 1; i <= 7; ++i) if (s & bit(i)) {
        if (s & adj[i] & (core - 1)) return false;
        if (popcount((~s) & adj[i] & ~core) < threshold[i]) return false;
    }
    return true;
}

// 二回目は R の代わりに −#L を最小化し、二出力手の個数を調べる。
void run(bool count_only) {
    auto adj = neighbors();
    // キーのビット0は接点の占有でなく、直前が C または空語なら 1。
    unordered_map<Bits, int> frontier{{~Bits(0), 0}};
    for (int k = 1; k <= 8; ++k) {
        unordered_map<Bits, int> after;
        auto add = [&](Bits key, int score) {
            auto [it, fresh] = after.emplace(key, score);
            if (!fresh) it->second = min(it->second, score);
        };
        for (auto [key, score] : frontier) {
            Bits s = key & ~Bits(1);
            // 木の中の通常手。接点は毎回どちらの占有でも許す。
            for (Bits p = 0; p <= 1; ++p) {
                Bits pos = s | p;
                for (int i = 0; i <= 7; ++i) if (pos & bit(i)) {
                    Bits in = adj[i] & pos, out = adj[i] & ~pos;
                    // 各組の葉では、穴を番号の小さい側に揃える。
                    in = (in & core) | low(in & ~core);
                    out = (out & core) | bit_floor(out & ~core);
                    for (Bits a = in; a; a -= low(a)) for (Bits c = out; c; c -= low(c)) {
                        Bits t = pos ^ bit(i) ^ low(a) ^ low(c);
                        // 同じ付け根の葉から葉へ跳んだとき、穴の枚数は不変。
                        if (!((low(a) | low(c)) & core)) t ^= low(a) ^ low(c);
                        if ((t & 1) != p) {
                            // C または D。C が続く場合だけ必要回数が増える。
                            add(t, score + (count_only ? 0 : int(t & key & 1)));
                        } else {
                            add((t & ~Bits(1)) | (key & 1), score);
                        }
                    }
                }
            }
            // 接点が中点で外と跳ぶ。U なら隣駒を除き、L なら穴を埋めて一点引く。
            for (Bits a = adj[0]; a; a -= low(a))
                add(s ^ low(a), score - int(!(s & low(a))));
        }
        int full = 99, empty = 99, final_count = 0;
        for (auto [key, r] : after) if (accept(adj, key)) {
            full = min(full, r);
            empty = min(empty, r + int(key & 1));
            ++final_count;
        }
        assert(k >= 6 || !final_count);
        if (count_only) {
            assert(k + full >= 6);
            if (final_count) cout << "two-output " << k << ' ' << k + full << '\n';
        } else {
            assert(full >= 14 - 2 * k && empty >= 15 - 2 * k);
            cout << k << ' ' << after.size() << ' ' << final_count << ' '
                 << full << ' ' << empty << '\n';
        }
        frontier = std::move(after);
    }
}
}  // namespace

int main() {
    run(false);
    run(true);
}
