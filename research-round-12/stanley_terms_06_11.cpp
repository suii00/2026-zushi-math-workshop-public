// Reproducible zero-based greedy S(0,4) terms for finite candidate checks.
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr int last = 65536;
    std::vector<int> terms{0, 4};
    std::vector<uint8_t> forbidden(9);
    forbidden[8] = 1;
    for (int value = 5; static_cast<int>(terms.size()) <= last; ++value) {
        if (value < static_cast<int>(forbidden.size()) && forbidden[value]) continue;
        if (static_cast<int>(terms.size()) < last) {
            if (static_cast<int>(forbidden.size()) <= 2 * value)
                forbidden.resize(2 * value + 1);
            for (int previous : terms) forbidden[2 * value - previous] = 1;
        }
        terms.push_back(value);
    }
    for (int term : terms) std::cout << term << '\n';
}
