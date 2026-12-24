// Direct finite game verification, with a colex rank for sorted quadruples.
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

using Position = std::array<int,4>;

int choose(int n, int k) {
    if (n < k) return 0;
    int result = 1;
    for (int i = 1; i <= k; ++i) result = result * (n + 1 - i) / i;
    return result;
}

int rank(const Position& x) {
    return choose(x[3]+3,4) + choose(x[2]+2,3) + choose(x[1]+1,2) + x[0];
}

bool cold(const Position& x, const std::vector<bool>& memo) {
    if (x[2] == 0) return true;
    for (int i = 0; i < 4; ++i) {
        if (i && x[i] == x[i-1]) continue;
        for (int z = 0; z < x[i]; ++z) {
            auto child = x;
            child[i] = z;
            std::sort(child.begin(), child.end());
            if (memo[rank(child)]) return false;
        }
    }
    return true;
}

int main(int argc, char** argv) {
    const int bound = argc == 2 ? std::stoi(argv[1]) : 120;
    if (bound < 18 || bound > 150) return 2;
    std::vector<bool> memo(choose(bound+4,4));
    const std::array<std::array<int,2>,6> base{{{5,9},{7,10},{8,11},{12,13},{14,16},{15,17}}};
    int count = 0, total = 0, positive = 0;
    for (int d=0; d<=bound; ++d)
      for (int c=0; c<=d; ++c)
        for (int b=0; b<=c; ++b)
          for (int a=0; a<=b; ++a) {
              const Position x{a,b,c,d};
              if (rank(x) != total++) return 3;
              const bool result = cold(x, memo);
              memo[rank(x)] = result;
              if (a != 2 || b != 4) continue;
              ++count;
              positive += result;
              const bool expected = c < 18
                  ? std::find(base.begin(),base.end(),std::array<int,2>{c,d}) != base.end()
                  : ((c%4 == 2 || c%4 == 3) && d == c+2);
              if (expected != result) {
                  std::cerr << "mismatch " << c << ' ' << d << ": " << result << '\n';
                  return 1;
              }
              if (d < 18 && result) std::cout << "base pair " << c << ' ' << d << '\n';
          }
    std::cout << "sorted positions " << total << ", (2,4) positions " << count
              << ", losing " << positive << ", bound " << bound << '\n';
}
