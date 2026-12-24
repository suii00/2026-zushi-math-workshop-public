// Count all distinct old-pair exclusions for every cut of S(0,4).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr int bound = 8192;
    std::vector<int> a{0,4};
    std::vector<uint16_t> first(9);
    first[8] = 1;
    for (int x = 5; a.size() <= 2*bound; ++x) {
        if (x < (int)first.size() && first[x]) continue;
        int j = a.size();
        if (j < 2*bound) {
            first.resize(2*x+1);
            for (int y : a) {
                if (!first[2*x-y]) first[2*x-y] = j;
            }
        }
        a.push_back(x);
    }
    std::vector<int> diff(bound+2);
    int p = 1;
    for (int y = 5; y < a.back(); ++y) {
        if (y == a[p+1]) {
            ++p;
            continue;
        }
        int j = first.at(y);
        assert(j > 0 && j <= p);
        int left = std::max(j, p/2) + 1, right = std::min(p, bound);
        if (left <= right) {
            ++diff[left];
            --diff[right+1];
        }
    }
    int count = 0, minimum = 0, min_holes = 1, at = 0;
    std::cout << "k a_k a_2k holes distinct_old\n";
    for (int k = 1; k <= bound; ++k) {
        count += diff[k];
        if (k < 16) continue;
        int holes = a[2*k] - a[k] - k;
        if (!at || 1LL*count*min_holes < 1LL*minimum*holes) {
            minimum = count;
            min_holes = holes;
            at = k;
        }
        if (!(k & (k-1))) {
            std::cout << k << ' ' << a[k] << ' ' << a[2*k] << ' ' << holes
                      << ' ' << count << '\n';
            std::vector<bool> marked(a[2*k] - a[k]);
            for (int j = 1; j < k; ++j) {
                for (int i = 0; i < j; ++i) {
                    int y = 2*a[j] - a[i];
                    if (a[k] <= y && y < a[2*k]) marked[y-a[k]] = true;
                }
            }
            assert(std::count(marked.begin(), marked.end(), true) == count);
        }
    }
    std::cout << "minimum over 16.." << bound << " at " << at << ": "
              << minimum << '/' << min_holes << '\n';
}
