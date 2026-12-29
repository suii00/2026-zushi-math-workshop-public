// Independent check of the two-entry condition, C++20.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>

namespace {
constexpr int width = 8;
constexpr int length = 20;
using Row = std::array<int, width>;
struct Move {
    int input;
    Row output;
};
struct Totals {
    std::uint64_t multisets = 0;
    std::uint64_t checked = 0;
    std::uint64_t yes = 0;
    std::uint64_t single = 0;
};
struct Check {
    int n;
    Row cap;
    int size = 0;
    std::array<Move, length> moves{};
    Row delta{}, start{}, finish{};
    std::vector<unsigned> dead;
    unsigned stamp = 0;
    Totals totals;
    std::vector<Move> labels;
    std::mt19937 engine{314159};

    Check(int count, Row limit, int depth) :
        n(count), cap(limit), dead(1U << depth) {}

    // Every move occurrence is distinct. The occupied counts at an intermediate
    // time depend only on which occurrences have been used, so failed sets can
    // be memoized. No entry counts are read by this search.
    bool execute(unsigned todo, Row here) {
        if (todo == 0) return here == finish;
        if (dead[todo] == stamp) return false;
        for (int i = 0; i < size; ++i) {
            if ((todo & (1U << i)) == 0) continue;
            const auto &m = moves[i];
            if (here[m.input] == 0) continue;
            Row next = here;
            --next[m.input];
            bool legal = true;
            for (int j = 0; j < n; ++j) {
                next[j] += m.output[j];
                if (next[j] > cap[j]) {
                    legal = false;
                    break;
                }
            }
            if (legal && execute(todo ^ (1U << i), next)) return true;
        }
        dead[todo] = stamp;
        return false;
    }

    // Directly inspect all nonempty subsets of sites that are consumed at least
    // once. Neither a strongly connected decomposition nor a search for
    // directed branchings is used.
    int minimum_entries() const {
        unsigned active = 0, initial = 0, slack = 0;
        std::array<unsigned, length> support{};
        for (int j = 0; j < n; ++j) {
            if (start[j] != 0) initial |= 1U << j;
            if (finish[j] < cap[j]) slack |= 1U << j;
        }
        for (int i = 0; i < size; ++i) {
            active |= 1U << moves[i].input;
            for (int j = 0; j < n; ++j)
                if (moves[i].output[j]) support[i] |= 1U << j;
        }
        int answer = 2;
        for (unsigned x = active; x; x = (x - 1) & active) {
            int count = ((x & initial) != 0) + ((x & slack) != 0);
            for (int i = 0; i < size && count < answer; ++i) {
                if (!(x & (1U << moves[i].input)) && (x & support[i])) ++count;
            }
            answer = std::min(answer, count);
            if (!answer) break;
        }
        return answer;
    }

    void inspect() {
        ++totals.checked;
        int entries = minimum_entries();
        if (++stamp == 0) {
            std::fill(dead.begin(), dead.end(), 0);
            ++stamp;
        }
        bool ok = execute((1U << size) - 1, start);
        if (ok) ++totals.yes;
        if (entries == 1) ++totals.single;
        if (ok != (entries >= 2)) {
            std::cout << "mismatch " << entries << " " << ok << '\n';
            auto show = [this](Row a) {
                for (int j = 0; j < n; ++j) std::cout << " " << a[j];
                std::cout << '\n';
            };
            show(cap);
            show(start);
            show(finish);
            for (int i = 0; i < size; ++i) {
                std::cout << "input " << moves[i].input << " ->";
                show(moves[i].output);
            }
            std::exit(EXIT_FAILURE);
        }
    }

    void initial_counts(int j) {
        if (j == n) {
            inspect();
            return;
        }
        for (int x = std::max(0, -delta[j]); x <= std::min(cap[j], cap[j] - delta[j]); ++x) {
            start[j] = x;
            finish[j] = x + delta[j];
            initial_counts(j + 1);
        }
    }

    void add_label(int j, Move m) {
        if (j == n) {
            labels.push_back(m);
            return;
        }
        int top = m.input == j ? 0 : cap[j];
        for (int y = 0; y <= top; ++y) {
            m.output[j] = y;
            add_label(j + 1, m);
        }
    }

    void enumerate(int first, int remaining) {
        bool possible = true;
        for (int j = 0; j < n; ++j) {
            // Even if every later move consumes this site it will overflow.
            if (delta[j] > cap[j] + remaining) return;
            if (delta[j] > cap[j] || delta[j] < -cap[j]) possible = false;
        }
        if (possible) {
            ++totals.multisets;
            initial_counts(0);
        }
        if (!remaining) return;
        for (int i = first; i < static_cast<int>(labels.size()); ++i) {
            const auto &m = labels[i];
            moves[size++] = m;
            --delta[m.input];
            for (int j = 0; j < n; ++j) delta[j] += m.output[j];
            enumerate(i, remaining - 1);
            for (int j = 0; j < n; ++j) delta[j] -= m.output[j];
            ++delta[m.input];
            --size;
        }
    }

    // Balanced random instances. Each output column is spread among labels
    // whose input is a different site. Neither exact test guides generation.
    unsigned draw(unsigned k) { return engine() % k; }

    void sample(int iterations) {
        for (int rep = 0; rep < iterations; ++rep) {
            size = 5 + static_cast<int>(draw(11));
            Row out{};
            while (true) {
                out.fill(0);
                for (int i = 0; i < size; ++i) {
                    int at = static_cast<int>(draw(n));
                    moves[i] = Move{at, {}};
                    ++out[at];
                }
                bool valid = true;
                for (int j = 0; j < n; ++j)
                    if (out[j] > cap[j] * (1 + size - out[j])) valid = false;
                if (valid) break;
            }
            for (int j = 0; j < n; ++j) {
                const int jobs = out[j];
                // Leave the ends frequently at zero and capacity.
                while (true) {
                    start[j] = draw(2) ? 0 : static_cast<int>(draw(cap[j] + 1));
                    finish[j] = draw(2) ? cap[j] : static_cast<int>(draw(cap[j] + 1));
                    out[j] = jobs + finish[j] - start[j];
                    if (out[j] >= 0 && out[j] <= (size - jobs) * cap[j]) break;
                }
                while (out[j]) {
                    int i = static_cast<int>(draw(size));
                    if (moves[i].input == j || moves[i].output[j] == cap[j]) continue;
                    int room = std::min(out[j], cap[j] - moves[i].output[j]);
                    int take = 1 + static_cast<int>(draw(room));
                    out[j] -= take;
                    moves[i].output[j] += take;
                }
            }
            inspect();
        }
        print("sample", 15);
    }

    void print(const char *tag, int bound) const {
        std::cout << tag << " ";
        for (int j = 0; j < n; ++j) std::cout << cap[j];
        std::cout << " " << bound << " " << totals.multisets << " "
                  << totals.checked << " " << totals.yes << " "
                  << totals.single << std::endl;
    }

    void all(int bound) {
        for (int i = 0; i < n; ++i) add_label(0, Move{i, {}});
        enumerate(0, bound);
        print("all", bound);
    }
};
void all(int n, Row cap, int bound) {
    Check(n, cap, bound).all(bound);
}
} // namespace
int main() {
    all(2, {3, 5}, 10);
    all(3, {1, 1, 1}, 9);
    all(3, {1, 1, 2}, 8);
    all(3, {1, 2, 2}, 8);
    all(3, {2, 2, 2}, 7);
    all(4, {1, 1, 1, 1}, 6);
    all(4, {1, 1, 1, 2}, 5);
    all(4, {2, 2, 2, 2}, 4);
    all(5, {1, 1, 1, 1, 1}, 5);
    Check(6, {1, 1, 1, 1, 1, 1}, 15).sample(100000);
    Check(7, {1, 1, 1, 2, 2, 3, 4}, 15).sample(100000);
    Check(8, {1, 2, 2, 3, 4, 5, 6, 7}, 15).sample(100000);
}
