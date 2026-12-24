// Independently enumerate the losing completions of the first two heaps.
#include <array>
#include <cstdint>
#include <iostream>

namespace {
constexpr unsigned Side = 1024;
constexpr unsigned Third = 2048;
using Threats = std::array<std::array<bool, Third>, Side>;

// row[a][c] records a losing position with b' < b in the current row.
// col[b][c] records a losing position with a' < a in the current column.
using Completions = std::array<std::array<unsigned, Side>, Side>;
Threats row{}, col{};
Completions plain{}, with_pass{};

bool solve(Completions& answer, bool can_pass) {
    row = {};
    col = {};
    for (unsigned a = 0; a < Side; ++a) {
        for (unsigned b = 0; b < Side; ++b) {
            unsigned c = 0;
            for (; c < Third; ++c) {
                if (row[a][c] || col[b][c]) continue;
                if (can_pass && (a || b || c) && plain[a][b] == c) continue;
                // No earlier c in this line was losing. Once this one is
                // losing, all larger c can move to it and are winning.
                row[a][c] = col[b][c] = true;
                answer[a][b] = c;
                break;
            }
            if (c == Third) return false;
        }
    }
    return true;
}
}

int main() {
    if (!solve(plain, false) || !solve(with_pass, true)) return 1;
    for (unsigned a = 0; a < Side; ++a) {
        for (unsigned b = 0; b < Side; ++b) {
            if (plain[a][b] != (a ^ b)) return 2;
            const unsigned c = with_pass[a][b];
            std::cout.put(static_cast<char>(c & 255));
            std::cout.put(static_cast<char>(c >> 8));
        }
    }
    return std::cout ? 0 : 3;
}
