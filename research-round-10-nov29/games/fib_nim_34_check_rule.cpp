// Problem 03: Verify exact Zeckendorf characterization of k*(c) on (3,4,c) for ALL 0<=c<=1000.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

static inline size_t idx3(int a, int b, int c) {
    return static_cast<size_t>(c) * (c + 1) * (c + 2) / 6 +
           static_cast<size_t>(b) * (b + 1) / 2 + a;
}

int predict_k(int c) {
    if (c == 0) return 1;
    std::vector<int> fibs = {1, 2};
    while (fibs.back() + fibs[fibs.size() - 2] <= c)
        fibs.push_back(fibs.back() + fibs[fibs.size() - 2]);
    std::vector<int> terms;
    int rem = c;
    for (int i = static_cast<int>(fibs.size()) - 1; i >= 0; --i) {
        if (fibs[i] <= rem) {
            terms.push_back(fibs[i]);
            rem -= fibs[i];
        }
    }
    std::reverse(terms.begin(), terms.end());
    if (terms[0] == 2) return 2;
    if (terms.size() >= 2 && terms[0] == 1 && terms[1] == 3) return 3;
    return 1;
}

int main() {
    const int M = 1000;
    const uint16_t INF = 2 * M + 10;
    const size_t N = idx3(0, 0, M + 1);
    std::vector<uint16_t> best(N, INF);
    std::vector<int> best_pile(N, -1); // which sorted pile was reduced? Wait: track pile for (3,4,c) directly!

    auto push_move = [&](int x0, int x1, int x2, uint16_t take, bool is_p) {
        if (x0 > x1) std::swap(x0, x1);
        if (x1 > x2) std::swap(x1, x2);
        if (x0 > x1) std::swap(x0, x1);
        size_t id = idx3(x0, x1, x2);
        if (take < best[id]) best[id] = take;
    };

    for (int c = 0; c <= M; ++c) {
        for (int b = 0; b <= c; ++b) {
            for (int a = 0; a <= b; ++a) {
                size_t id = idx3(a, b, c);
                uint16_t W = best[id];
                bool is_p = (W == INF);
                if (W >= 3) {
                    int max_t = is_p ? M : static_cast<int>((W - 1) / 2);
                    for (int t = 1; t <= std::min(max_t, M - c); ++t) push_move(a, b, c + t, t, is_p);
                    for (int t = 1; t <= std::min(max_t, M - b); ++t) push_move(a, b + t, c, t, is_p);
                    for (int t = 1; t <= std::min(max_t, M - a); ++t) push_move(a + t, b, c, t, is_p);
                }
            }
        }
    }

    int matches = 0, mismatches = 0;
    for (int c = 0; c <= M; ++c) {
        int x[3] = {3, 4, c};
        std::sort(x, x + 3);
        int actual = best[idx3(x[0], x[1], x[2])];
        int pred = predict_k(c);
        if (actual == pred) ++matches;
        else {
            ++mismatches;
            std::cout << "MISMATCH at c=" << c << ": actual=" << actual << " pred=" << pred << "\n";
        }
    }
    std::cout << "Zeckendorf rule verified on (3,4,c) for 0<=c<=1000: matches=" << matches
              << "/1001, mismatches=" << mismatches << "\n";
    return mismatches ? 1 : 0;
}
