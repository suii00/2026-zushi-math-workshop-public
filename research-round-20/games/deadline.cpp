// Stream Van Eck's sequence and check the fixed 743/335 prefix deadline.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>

int main() {
    constexpr int bound = 50000000;
    constexpr int horizon = 743LL * bound / 335;
    std::vector<int> last(horizon, -1);
    int value = 0, missing = 0, start = 100, count = 0, new_count = 0;
    int num = 0, den = 1;
    std::cout << "first_prefix missing first_seen_prefix deadline slack\n";
    for (int t = 0; t < horizon; ++t) {
        int prev = last[value];
        last[value] = t;
        if (missing == value) {
            while (last[missing] >= 0) ++missing;
            if (t >= 100) {
                ++count;
                int deadline = 743LL * start / 335;
                if (t >= 2000000) {
                    ++new_count;
                    std::cout << start << ' ' << value << ' ' << t+1 << ' '
                              << deadline << ' ' << deadline-t-1 << '\n';
                    if ((t+1LL)*den > 1LL*num*start) {
                        num = t+1;
                        den = start;
                    }
                }
                if (t >= deadline) {
                    std::cout << "violation at " << start << '\n';
                    return 1;
                }
                start = t+1;
                if (start > bound) break;
            }
        }
        value = prev < 0 ? 0 : t-prev;
    }
    assert(start > bound);
    int g = std::gcd(num, den);
    std::cout << "verified 100.." << bound << ", plateaus " << count
              << ", first occurrences past 2M " << new_count
              << ", largest ratio for those plateaus " << num/g << '/' << den/g << '\n';
}
