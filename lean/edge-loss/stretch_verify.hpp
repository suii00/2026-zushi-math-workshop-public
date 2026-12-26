#pragma once

// Check successful plays and exhaustive coverage of one parity vector.
// No moves, edge IDs, independent set values, or branch stack are imported
// from the search.  Failures remain fatal in builds with NDEBUG.
#include <array>
#include <bit>
#include <stdexcept>

namespace replay {
namespace detail {
inline void require(bool condition, const char* message) {
    if (!condition) [[unlikely]] throw std::logic_error(message);
}

constexpr int max_core = 7, max_paths = max_core + 3, max_length = 5;
constexpr int max_vertices = max_core + max_paths * max_length;

struct Region {
    std::array<int, max_paths> lower{};
    int free_bits = 0;
};

struct State {
    bool active = false, extra = false;
    int core = 0, root = 0, paths = 0, base_alpha = 0;
    std::array<int, max_paths> source{}, target{}, parity{};
    // Each descent raises one lower bound by 2. At most 20 descents
    // and 9 pending siblings per descent are possible.
    std::array<Region, 1 + 2 * max_paths * (max_paths - 1)> stack{};
    int depth = 0;

    bool parallel(int i, int j) const {
        return (source[i] == source[j] && target[i] == target[j]) ||
               (source[i] == target[j] && target[i] == source[j]);
    }

    void push(Region child, int index) {
        require(child.free_bits & (1 << index), "extension of frozen path");
        child.lower[index] += 2;
        require(child.lower[index] <= max_length, "unverified longer branch");
        require(depth < static_cast<int>(stack.size()), "branch stack overflow");
        stack[depth++] = child;
    }

    // Require either i positive or (i zero and j positive). Push in
    // reverse order. Two frozen zero paths give an empty region.
    bool split_parallel(const Region& node) {
        for (int i = 1; i < paths; ++i) {
            if (node.lower[i] != 0) continue;
            for (int j = 0; j < i; ++j) {
                if (node.lower[j] != 0 || !parallel(i,j)) continue;
                if (node.free_bits & (1 << j)) {
                    Region second = node;
                    second.free_bits &= ~(1 << i);
                    push(second,j);
                }
                if (node.free_bits & (1 << i)) push(node,i);
                return true;
            }
        }
        return false;
    }

    bool next(Region& node) {
        while (depth > 0) {
            node = stack[--depth];
            if (!split_parallel(node)) return true;
        }
        return false;
    }

    // Classify a point outside the covered orthant by the FIRST
    // unprotected coordinate that increased. Protected coordinates
    // must stay free in every child.
    void split_remaining(const Region& node, int protected_bits) {
        const int left = node.free_bits & ~protected_bits;
        for (int k = paths-1; k >= 0; --k) {
            if (!(left & (1 << k))) continue;
            Region child = node;
            child.free_bits &= ~(left & ((1 << k)-1));
            push(child,k);
        }
    }
};

inline State state;

// Reference graph has ONE internal vertex on every odd path and TWO
// on every even path, except that an odd loop uses THREE. Thus all
// kernel subsets are feasible and no
// zero-length or parallel-edge penalty is needed. Evaluate the actual
// independent set choices on each short path. An even subdivision adds
// half its new vertices to alpha, in either direction via a common
// subdivision of this graph and the current simple graph.
inline int reference_alpha(const State& s) {
    int answer = 0;
    for (unsigned int set = 0; set < (1u << s.core); ++set) {
        int size = std::popcount(set);
        for (int j = 0; j < s.paths; ++j) {
            const bool left = (set & (1u << s.source[j])) == 0;
            const bool right = (set & (1u << s.target[j])) == 0;
            size += s.parity[j] ? (left && right) : (left || right);
            if (s.source[j] == s.target[j] && s.parity[j]) ++size;
        }
        if (answer < size) answer = size;
    }
    return answer;
}

struct Edge {
    int u, v, path, hits, middle;
};

} // namespace detail

inline void begin(int v, int root, const int* from, const int* to, const int* parity,
                  bool extra = false) {
    using detail::require;
    auto& s = detail::state;
    require(!s.active, "previous vector not finished");
    require(1 <= v && v <= detail::max_core && 0 <= root && root < v, "kernel size or root");
    require(from && to && parity, "missing input");
    s.extra = extra;
    s.core = v;
    s.root = root;
    s.paths = v+3;
    detail::Region base;
    base.free_bits = (1 << s.paths)-1;
    for (int j = 0; j < s.paths; ++j) {
        require(0 <= from[j] && from[j] < v && 0 <= to[j] && to[j] < v, "bad kernel edge");
        require(parity[j] == 0 || parity[j] == 1, "bad initial parity");
        s.source[j] = from[j];
        s.target[j] = to[j];
        s.parity[j] = parity[j];
        base.lower[j] = parity[j] + (from[j] == to[j] ? 2 : 0);
    }
    s.base_alpha = detail::reference_alpha(s);
    s.stack[0] = base;
    s.depth = 1;
    s.active = true;
}

inline void accept(const int* h, int flex, int best, int cost,
                   const int* a, const int* b, const int* c) {
    using detail::require;
    auto& s = detail::state;
    detail::Region node;
    require(s.active && s.next(node), "unexpected play");
    require(h && a && b && c, "missing play data");
    require(flex == node.free_bits && best >= 0 && (best & ~flex) == 0, "wrong branch mask");
    int n = s.core, alpha = s.base_alpha;
    for (int j = 0; j < s.paths; ++j) {
        require(h[j] == node.lower[j], "wrong length vector");
        n += h[j];
        const int ref = !s.parity[j] ? 2 : (s.source[j] == s.target[j] ? 3 : 1);
        alpha += (h[j] - ref)/2;
    }
    require(n <= detail::max_vertices && 1 <= cost && cost < n, "size or play length");
    require(5*(cost+alpha-n) <= n-1, "cost exceeds strict bound");

    // Reconstruct the graph from scratch in path order. An unordered
    // physical edge gets an index starting at 1, zero denotes a nonedge.
    unsigned char index[detail::max_vertices][detail::max_vertices]{};
    detail::Edge edges[detail::max_vertices + 4];
    int fresh = s.core, number = 0;
    for (int j = 0; j < s.paths; ++j) {
        int u = s.source[j];
        for (int t = 0; t <= h[j]; ++t) {
            const int w = t < h[j] ? fresh++ : s.target[j];
            require(w < n && u != w && !index[u][w], "non-simple path subdivision");
            ++number;
            require(number <= n+3, "edge overflow");
            edges[number] = {u,w,j,0,-1};
            index[u][w] = index[w][u] = static_cast<unsigned char>(number);
            u = w;
        }
    }
    require(fresh == n && number == n+3, "subdivision size");
    bool occupied[detail::max_vertices];
    for (int i = 0; i < n; ++i) occupied[i] = true;
    auto use = [&](int u, int mid) {
        const int id = index[u][mid];
        require(id != 0, "missing edge");
        ++edges[id].hits;
        edges[id].middle = mid;
    };
    auto vertex = [n](int u) { return 0 <= u && u < n; };
    int openings = 0;
    for (int i = 0; i < cost; ++i) {
        const int u = a[i], mid = b[i], w = c[i];
        require(vertex(u) && vertex(mid) && u != mid && occupied[u] && occupied[mid],
                "missing pegs");
        use(u,mid);
        if (i == 0 || (s.extra && w == -1)) {
            require(mid == s.root && w == -1 && ++openings <= 2, "bad U");
        } else {
            require(vertex(w) && !occupied[w], "invalid landing");
            use(w,mid);
            occupied[w] = true;
        }
        occupied[u] = occupied[mid] = false;
    }
    int valid = 0;
    for (int i = 1; i <= number; ++i) {
        const auto& e = edges[i];
        require(!(occupied[e.u] && occupied[e.v]), "dependent final set");
        if (e.hits == 1 && !occupied[e.middle]) valid |= 1 << e.path;
    }
    require((best & ~valid) == 0, "missing extension witness");
    s.split_remaining(node,best);
}

inline void finish() {
    auto& s = detail::state;
    detail::Region leftover;
    detail::require(s.active && !s.next(leftover), "uncovered length vector");
    s.active = false;
}
} // namespace replay
