// Probe the two rooted lower bounds on all unlabelled trees of bounded order.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>

using Tree = std::vector<std::vector<int>>;
using Mask = std::uint32_t;

std::string rooted_shape(const Tree& tree, int vertex, int parent) {
    std::vector<std::string> subtrees;
    for (int child : tree[vertex]) {
        if (child != parent) subtrees.push_back(rooted_shape(tree, child, vertex));
    }
    std::sort(subtrees.begin(), subtrees.end());
    std::string shape = "(";
    for (const auto& subtree : subtrees) shape += subtree;
    return shape + ")";
}

std::vector<Tree> add_leaf(const std::vector<Tree>& trees) {
    std::map<std::string, Tree> unique;
    for (const auto& tree : trees) {
        int leaf = static_cast<int>(tree.size());
        for (int parent = 0; parent < leaf; ++parent) {
            Tree larger = tree;
            larger[parent].push_back(leaf);
            larger.push_back({parent});
            auto shape = rooted_shape(larger, 0, -1);
            for (int root = 1; root <= leaf; ++root) {
                shape = std::min(shape, rooted_shape(larger, root, -1));
            }
            unique.try_emplace(std::move(shape), std::move(larger));
        }
    }
    std::vector<Tree> result;
    result.reserve(unique.size());
    for (auto& entry : unique) result.push_back(std::move(entry.second));
    return result;
}

// Return the independent-set optima without and with the current vertex.
std::pair<int, int> independence(const Tree& tree, int vertex, int parent) {
    int excluded = 0;
    int included = 1;
    for (int child : tree[vertex]) {
        if (child == parent) continue;
        auto [without_child, with_child] = independence(tree, child, vertex);
        excluded += std::max(without_child, with_child);
        included += without_child;
    }
    return {excluded, included};
}

std::vector<int> optimal_peg_counts(const Tree& tree) {
    const int size = static_cast<int>(tree.size());
    std::vector<std::pair<Mask, Mask>> jumps;
    for (int middle = 0; middle < size; ++middle) {
        for (int from : tree[middle]) {
            for (int to : tree[middle]) {
                if (from == to) continue;
                Mask remove = (Mask{1} << from) | (Mask{1} << middle);
                jumps.emplace_back(remove, Mask{1} << to);
            }
        }
    }
    const Mask full = (Mask{1} << size) - 1;
    std::vector<int> memo(full + 1, -1);
    const auto best = [&](auto&& solve, Mask state) -> int {
        if (memo[state] >= 0) return memo[state];
        int result = -1;
        for (auto [remove, land] : jumps) {
            if ((state & remove) == remove && !(state & land)) {
                result = std::max(result, solve(solve, (state ^ remove) | land));
            }
        }
        memo[state] = result < 0 ? std::popcount(state) : result;
        return memo[state];
    };

    std::vector<int> scores;
    for (int hole = 0; hole < size; ++hole) {
        scores.push_back(best(best, full ^ (Mask{1} << hole)));
    }
    return scores;
}

int main(int argc, char** argv) {
    const int limit = argc == 2 ? std::stoi(argv[1]) : 13;
    if (argc > 2 || limit < 2 || limit > 17) {
        std::cerr << "Usage: probe_tree_bounds [maximum order from 2 to 17]\n";
        return 2;
    }
    std::vector<Tree> trees = {{{1}, {0}}};
    std::size_t total_trees = 0;
    for (int size = 2; size <= limit; ++size) {
        if (size > 2) trees = add_leaf(trees);
        total_trees += trees.size();
        std::size_t failures = 0;
        for (const auto& tree : trees) {
            auto [excluded, included] = independence(tree, 0, -1);
            const int alpha = std::max(excluded, included);
            const auto scores = optimal_peg_counts(tree);
            for (int root = 0; root < size; ++root) {
                int best_neighbor = 0;
                for (int neighbor : tree[root]) {
                    best_neighbor = std::max(best_neighbor, scores[neighbor]);
                }
                const int root_score = scores[root];
                if (2 * root_score >= alpha - 1 && root_score + best_neighbor >= alpha + 1) continue;
                ++failures;
                if (failures == 1) {
                    std::cout << "First failing root at order " << size << ": " << root
                              << ", alpha=" << alpha << ", root score=" << root_score
                              << ", neighbor score=" << best_neighbor << ", edges=";
                    for (int from = 0; from < size; ++from) {
                        for (int to : tree[from]) if (from < to) std::cout << ' ' << from << '-' << to;
                    }
                    std::cout << '\n';
                }
            }
        }
        std::cout << size << ": " << trees.size() << " trees, " << failures
                  << " failing rooted choices" << std::endl;
    }
    std::cout << "Total trees: " << total_trees << '\n';
}
