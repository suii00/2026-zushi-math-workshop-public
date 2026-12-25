// Included after the definitions of Graph, Cost and explore in replay_trees.cpp.
namespace four {
bool nonpositive(int a, int b) {
    // Test a + b*phi <= 0 by comparing 2*a+b and -b*sqrt(5).
    int s = 2*a+b;
    if (!b) return s <= 0;
    if (b > 0) return s < 0 && s*s >= 5*b*b;
    return s <= 0 || s*s <= 5*b*b;
}

bool fits(Cost c, int z, int n) {
    int a = 1, b = 0;
    for (int i = 0; i < n-7; ++i) {
        int tmp = b;
        b += a;
        a = tmp;
    }
    return nonpositive(c.b-a-(1-z), c.l-b-z);
}

int add_edges(const Graph &tree, int mask) {
    const int n = int(tree.size());
    int calls = 0;
    for (int j = 1; j < n; ++j) {
        if (find(tree[0].begin(),tree[0].end(),j) != tree[0].end()) continue;
        if ((mask & 1) && (mask & bit(j))) continue;
        auto g = tree;
        g[0].push_back(j);
        g[j].push_back(0);
        vector<int> bad;
        explore(g,true,false,mask,[n](Cost c,int z) { return fits(c,z,n); },bad);
        if (!bad.empty()) throw runtime_error("unresolved added edge");
        ++calls;
    }
    return calls;
}

int run() {
    set<string> codes{"()"};
    for (int i = 1; i < 12; ++i) {
        set<string> next;
        for (const auto &s : codes) {
            auto g = decode(s);
            for (int j = 0; j < i; ++j)
                next.insert(encode(g,0,-1,j));
        }
        codes.swap(next);
    }

    int targets = 0, paths = 0, forks = 0, triples = 0;
    int added12 = 0, added13 = 0;
    for (auto &s : codes) {
        auto g = decode(s);
        vector<int> bad;
        targets += explore(g,true,true,-1,
            [](Cost c,int z) { return fits(c,z,12); },bad);
        for (int mask : bad) {
            if (s == path_code(12)) ++paths;
            else if (s == fork_code(12)) ++forks;
            else if (s == string(6,'(')+"(())(())(())"+string(6,')')) ++triples;
            else throw runtime_error("unresolved tree");
            added12 += add_edges(g,mask);
            auto larger = decode("("+s+")");
            for (int z : {0,1}) {
                if (z && (mask & 1)) continue;
                added13 += add_edges(larger,2*mask+z);
            }
        }
    }
    cout << "trees " << codes.size() << " targets " << targets << '\n';
    cout << "exceptions " << paths << " " << forks << " " << triples << '\n';
    cout << "added edge checks " << added12 << " " << added13 << '\n';
    return 0;
}
} // namespace four
