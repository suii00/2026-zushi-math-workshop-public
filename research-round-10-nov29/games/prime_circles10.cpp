// Problem 09: Extend Round-8 prime circle chains from n=1000, 1001 to n=2000, 2001
// using extend_circle.py's 2-edge reversal splice (insert(c, x, y, i, j)),
// and ALSO check decoupled 2-edge subdivision (and why it fails by parity).
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

std::vector<uint8_t> build_sieve(int max_val) {
    std::vector<uint8_t> is_prime(max_val + 1, 1);
    is_prime[0] = is_prime[1] = 0;
    for (int p = 2; p * p <= max_val; ++p) {
        if (is_prime[p]) {
            for (int m = p * p; m <= max_val; m += p) is_prime[m] = 0;
        }
    }
    return is_prime;
}

bool verify_circle(const std::vector<int>& c, const std::vector<uint8_t>& is_prime) {
    int n = static_cast<int>(c.size());
    std::vector<uint8_t> seen(n + 1, 0);
    for (int i = 0; i < n; ++i) {
        int a = c[i], b = c[(i + 1) % n];
        if (a < 1 || a > n || seen[a]) return false;
        seen[a] = 1;
        long long p = static_cast<long long>(a) * b - 1;
        if (p < 2 || p >= static_cast<long long>(is_prime.size()) || !is_prime[p]) return false;
    }
    return true;
}

int main() {
    const int LIMIT = 2001;
    auto is_prime = build_sieve((LIMIT + 2) * (LIMIT + 2) + 10);
    std::ifstream in("/tmp/prime_init.txt");
    if (!in) return 1;
    std::string line;
    std::mt19937 rng(10);

    while (std::getline(in, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        std::vector<int> c;
        int v;
        while (iss >> v) c.push_back(v);
        if (!verify_circle(c, is_prime)) return 2;
        int start_n = static_cast<int>(c.size());
        int target = (start_n % 2 == 0) ? 2000 : 2001;

        int min_hits = 1e9, min_hits_n = -1;
        double sum_hit_ratio = 0.0;
        int decoupled_steps = 0, steps = 0;

        while (static_cast<int>(c.size()) + 2 <= target) {
            int n = static_cast<int>(c.size());
            // Check decoupled subdivision (no reversal)
            int dec_x = 0, dec_y = 0;
            for (int e = 0; e < n; ++e) {
                int u = c[e], w = c[(e + 1) % n];
                if (is_prime[1LL * u * (n + 1) - 1] && is_prime[1LL * w * (n + 1) - 1]) ++dec_x;
                if (is_prime[1LL * u * (n + 2) - 1] && is_prime[1LL * w * (n + 2) - 1]) ++dec_y;
            }
            if (dec_x > 0 && dec_y > 0) ++decoupled_steps;

            // Check 2-edge reversal splice (extend_circle.py):
            // Choose ordering (x,y) in {(n+1,n+2), (n+2,n+1)} and two distinct edges i < j
            // where a*x-1 and b*y-1 are both prime (directed edges (c[k], c[(k+1)%n])).
            struct Choice { int x, y, i, j; };
            int best_x = 0, best_y = 0;
            std::vector<int> best_hits;
            int total_opts = 0;
            for (auto [x, y] : std::vector<std::pair<int,int>>{{n + 1, n + 2}, {n + 2, n + 1}}) {
                std::vector<int> hits;
                for (int i = 0; i < n; ++i) {
                    int a = c[i], b = c[(i + 1) % n];
                    if (is_prime[1LL * a * x - 1] && is_prime[1LL * b * y - 1]) hits.push_back(i);
                }
                total_opts += static_cast<int>(hits.size()) * (static_cast<int>(hits.size()) - 1) / 2;
                if (hits.size() >= 2 && hits.size() > best_hits.size()) {
                    best_hits = std::move(hits);
                    best_x = x;
                    best_y = y;
                }
            }
            if (best_hits.size() < 2) {
                std::cerr << "2-edge reversal splice failed at n=" << n << "\n";
                return 3;
            }
            if (static_cast<int>(best_hits.size()) < min_hits) {
                min_hits = best_hits.size();
                min_hits_n = n;
            }
            sum_hit_ratio += static_cast<double>(best_hits.size()) / n;
            ++steps;

            int idx1 = rng() % best_hits.size();
            int idx2 = rng() % (best_hits.size() - 1);
            if (idx2 >= idx1) ++idx2;
            int i = best_hits[idx1], j = best_hits[idx2];
            if (i > j) std::swap(i, j);

            // insert(c, x, y, i, j) = c[:i+1] + [x] + reversed(c[i+1:j+1]) + [y] + c[j+1:]
            std::vector<int> nxt;
            nxt.reserve(n + 2);
            for (int t = 0; t <= i; ++t) nxt.push_back(c[t]);
            nxt.push_back(best_x);
            for (int t = j; t >= i + 1; --t) nxt.push_back(c[t]);
            nxt.push_back(best_y);
            for (int t = j + 1; t < n; ++t) nxt.push_back(c[t]);
            c.swap(nxt);
        }
        if (!verify_circle(c, is_prime)) return 4;
        std::cout << "start_n=" << start_n << " reached_n=" << c.size()
                  << " steps=" << steps << " decoupled_possible_steps=" << decoupled_steps
                  << " min_compatible_edges=" << min_hits << " (at n=" << min_hits_n << ")"
                  << " avg_compatible_ratio=" << (sum_hit_ratio / steps) << "\n";

        std::string out_path = "research-round-10-nov29/games/circle-" + std::to_string(c.size()) + ".txt";
        std::ofstream out(out_path);
        for (size_t i = 0; i < c.size(); ++i) {
            if (i) out << ' ';
            out << c[i];
        }
        out << '\n';
    }
    return 0;
}
