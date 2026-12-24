// Recompute each plateau without consulting deadline.log. Score the fixed windows.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <utility>
#include <vector>

int main() {
    constexpr int limit = 50000000;
    const int horizon = 743LL * limit / 335;
    std::vector<int> a(horizon), seen(horizon, -1);
    std::vector<std::pair<int, int>> starts;
    int gap = 0;
    for (int t = 0; t < horizon; ++t) {
        int x = a[t];
        if (t+1 < horizon) a[t+1] = seen[x] < 0 ? 0 : t-seen[x];
        seen[x] = t;
        if (t < limit) {
            while (seen[gap] >= 0) ++gap;
            if (t >= 99 && (starts.empty() || starts.back().second != gap))
                starts.emplace_back(t+1, gap);
        }
    }
    std::fill(seen.begin(), seen.end(), 0);
    std::vector<int> rank(horizon);
    for (int t = 0; t < horizon; ++t) rank[t] = seen[a[t]]++;
    std::cout << "prefix gap max_score_2x256 max_score_4x128 max_score_2x512 max_score_4x256 max_score_8x128\n";
    int failures2 = 0, failures4 = 0;
    int larger2 = 0, larger4 = 0, larger8 = 0;
    for (auto [n, d] : starts) {
        std::array<long long, 512> two{}, four{};
        std::array<long long, 1024> two512{}, four256{}, eight128{};
        int end = 743LL * n / 335;
        for (int t = std::max(n-1, d); t < end-1; ++t) {
            if (a[t] != a[t-d]) continue;
            long long score = 2 - rank[t] + rank[t-d];
            int part = 8LL * (t-n+1) / (end-n);
            two[256 * (part/4) + a[t]%256] += score;
            four[128 * (part/2) + a[t]%128] += score;
            two512[512 * (part/4) + a[t]%512] += score;
            four256[256 * (part/2) + a[t]%256] += score;
            eight128[128 * part + a[t]%128] += score;
        }
        auto m2 = *std::max_element(two.begin(), two.end());
        auto m4 = *std::max_element(four.begin(), four.end());
        failures2 += m2 <= 0;
        failures4 += m4 <= 0;
        auto m2b = *std::max_element(two512.begin(), two512.end());
        auto m4b = *std::max_element(four256.begin(), four256.end());
        auto m8b = *std::max_element(eight128.begin(), eight128.end());
        larger2 += m2b <= 0;
        larger4 += m4b <= 0;
        larger8 += m8b <= 0;
        std::cout << n << ' ' << d << ' ' << m2 << ' ' << m4 << ' ' << m2b
                  << ' ' << m4b << ' ' << m8b << '\n';
    }
    std::cout << "plateaus " << starts.size() << " failures 2x256 " << failures2
              << " failures 4x128 " << failures4 << '\n';
    std::cout << "failures 2x512 " << larger2 << " failures 4x256 " << larger4
              << " failures 8x128 " << larger8 << '\n';
}
