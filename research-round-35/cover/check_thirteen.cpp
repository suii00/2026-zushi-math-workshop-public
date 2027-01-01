// Thirteen.md. The twenty words and their synchronization are from
// research-round-34/root/check_nine_cover.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required to check the closed families."
#endif

namespace {
using namespace std;
const array<string,20> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC",
    "UD", "UL", "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC", "DUC","DDD","DLL","DLD"
};
constexpr int W=20;

// Insert a two-letter identity just before or after a visible letter,
// or at the packed start. Interior jumps between letters are unchanged.
set<string> expand(string w, size_t limit) {
    set<string> all;
    vector<string> todo{w};
    while (!todo.empty()) {
        string a = todo.back();
        todo.pop_back();
        if (!all.insert(a).second || a.size()+2 > limit) continue;
        for (size_t i = 0; i <= a.size(); ++i) {
            auto insert_loop = [&](bool full) {
                todo.push_back(a.substr(0,i)+(full ? "DC" : "CD")+a.substr(i));
            };
            insert_loop(i == 0 || a[i-1] == 'C');
            if (i < a.size()) insert_loop(a[i] != 'C');
        }
    }
    return all;
}

using Triple = array<int,3>; // output, A, B
vector<Triple> single_rules;

// Attach B's root as a child to A's root.  Each operation of B must
// be synchronized, while A may also address the new exterior.
void join(const string &a, const string &b, string c, int i, int j,
          set<Triple> &rules) {
    if (a.size() < b.size() || c.size()+a.size()-b.size() > 4) return;
    if (b.empty()) {
        c += a;
        auto it = find(words.begin(), words.end(), c);
        if (it != words.end())
            rules.insert({static_cast<int>(it-words.begin()), i, j});
        return;
    }
    join(a.substr(1),b,c+a[0],i,j,rules);
    const string pair = a.substr(0,1)+b[0];
    if (pair == "DD") c += 'U';
    else if (pair == "DC") c += 'L';
    else if (pair != "CU" && pair != "DL" && pair != "LD" && pair != "UC") return;
    join(a.substr(1),b.substr(1),c,i,j,rules);
}

void build_rules() {
    vector<set<string>> left(W), right(W);
    for (int i = 0; i < W; ++i) {
        left[i] = expand(words[i],10);
        right[i] = expand(words[i],6);
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j)
        for (auto &a : left[i]) for (auto &b : right[j])
            join(a,b,"",i,j,rules);

    single_rules.assign(rules.begin(),rules.end());
}

// B and WP are pending outside pairs. S and T are closed ones.
// J and X are the original and subdividing vertices of a tree.
// K, V and (in the even case) Z include the unique black-black edge.
enum Type { B, WP, S, T, J, X, Y, K, V, Z, types };
enum Bond { attach, pair_edge, tree_edge, black_edge, close_core };
constexpr int none = -50;
constexpr int pending(Type c) { return c == B || c == WP; }

template<bool odd> struct Check {
    static constexpr int n = 24 + odd, low = 4 - odd, high = 10 + odd;
    static constexpr int maxR = n - 2*low, minR = 4 - odd;
    static constexpr Type entrance = odd ? J : K;
    // Bit 0 demands a hole at the root; bit 1 demands some J hole
    // in the open component. The latter condition is only used for even n.
    static constexpr int modes = odd ? 2 : 4;
    struct Row {
        signed char value[modes][W];
        Row() {
            for (auto& a : value) for (auto& x : a) x = none;
        }
        bool below(const Row& b) const {
            for (int i=0; i<modes; ++i) for (int w=0; w<W; ++w)
                if (value[i][w] > b.value[i][w]) return false;
            return true;
        }
        int close(int w) const {
            if constexpr (odd) return value[0][w];
            else return max<int>(value[2][w],value[0][w]-1);
        }
    };
    vector<Row> bucket[types][high+1][maxR+1];
    long long total = 0, roots[high+1][4] = {};
    int least[high+1] = {};

    void put(Type c, int h, int r, const Row& z) {
        assert(0 <= c && c < types && 0 <= h && h <= high && 0 <= r && r <= maxR);
        ++total;
        if (2*h+r == n && minR <= r && (c==S || c==T || c==entrance || c==Z)) {
            int gain = none;
            for (int w : {1,2,7}) {
                int g = c==entrance || c==Z ? z.close(w) : z.value[0][w];
                if (g != none) gain = max(gain,g+(w==2));
            }
            assert(low <= h && gain >= 5+odd);
            least[h] = min(least[h],gain);
            ++roots[h][c==S ? 0 : c==T ? 1 : c==entrance ? 2 : 3];
        }
        auto& rows = bucket[c][h][r];
        for (auto& a : rows) if (a.below(z)) return;
        erase_if(rows,[&](const auto& a){ return z.below(a); });
        rows.push_back(z);
    }

    Row combine(const Row& a, const Row& b, Bond kind) const {
        Row z;
        for (auto [d,x,y] : single_rules) {
            auto add = [&](int out, int i, int j, int penalty=0) {
                int l = a.value[i][x], r = b.value[j][y];
                if (l == none || r == none) return;
                z.value[out][d] = max<int>(z.value[out][d],l+r-penalty);
            };
            if (kind == pair_edge) {
                // At most one occupied endpoint. No root condition remains.
                add(0,0,1);
                add(0,1,0);
            } else if (kind == tree_edge) {
                auto bind = [&](int out, int i, int j) {
                    add(out,i,j+1);
                    add(out,i+1,j);
                    add(out+1,i+1,j);
                };
                bind(0,0,0);
                if constexpr (!odd) {
                    bind(2,2,0);
                    bind(2,0,2);
                }
            } else {
                // Across the black-black edge only the lower component closes.
                // Entering the core from outside closes its last component.
                for (int i=0; i<modes; ++i) {
                    if (!odd && (kind == black_edge || kind == close_core)) {
                        add(i,i,2);
                        add(i,i,0,1);
                    } else add(i,i,0);
                }
            }
        }
        return z;
    }

    void generate(int size, Type c, int h, int r) {
        auto join_all = [&](Type p, Type q, Bond kind) {
            int u = h-(kind==pair_edge);
            for (int i=0; i<=u; ++i) for (int j=0; j<=r; ++j) {
                if (kind==pair_edge && (i || j)) continue;
                // There is a single connected core. An outside attachment
                // may not put internal vertices on both sides of its edge.
                if (kind==attach && (c>=J || j>0) && r!=j) continue;
                if (kind==close_core && j!=0) continue;
                auto& left = bucket[p][i][j];
                auto& right = bucket[q][u-i][r-j];
                if (left.empty() || right.empty()) continue;
                int m = 2*i+j+pending(p), k = 2*(u-i)+r-j+pending(q);
                assert(m+k==size && 0<m && 0<k);
                for (auto& a : left) for (auto& b : right)
                    put(c,h,r,combine(a,b,kind));
            }
        };
        if (c==S) join_all(B,WP,pair_edge);
        if (c==T) join_all(WP,B,pair_edge);
        if (c==Y) join_all(X,J,tree_edge);
        if (c==J) join_all(J,Y,tree_edge);
        if constexpr (odd) {
            if (c==Z) join_all(Y,J,tree_edge);
        } else {
            if (c==K) {
                join_all(J,J,black_edge);
                join_all(J,V,tree_edge);
            }
            if (c==V) join_all(X,K,tree_edge);
            if (c==Z) join_all(V,J,tree_edge);
        }
        if (c<=X) join_all(c,S,attach);
        if (c==B || c==S) {
            join_all(c,T,attach);
            if (r>=minR) for (auto q : {entrance,Z}) join_all(c,q,close_core);
        }
    }

    void run() {
        for (auto& v : least) v = 100;
        for (auto c : {B,WP,J,X}) {
            Row a;
            a.value[0][0] = a.value[0][3] = (c==WP || c==X);
            a.value[0][1] = a.value[1][1] = 0;
            if constexpr (!odd) {
                if (c==J) a.value[2][1] = a.value[3][1] = 0;
            }
            put(c,0,c>=J,a);
        }
        for (int size=2; size<=n; ++size) {
            for (int b=0; b<types; ++b) for (int h=0; h<=high; ++h) {
                Type c = static_cast<Type>(b);
                int r = size-2*h-pending(c);
                if (0<=r && r<=maxR) generate(size,c,h,r);
            }
        }
        cout << "size " << n << ", productions " << total << "\n";
        for (int h=low; h<=high; ++h) {
            cout << h << " " << n-2*h << " " << least[h];
            for (auto p : roots[h]) { assert(p>0); cout << " " << p; }
            cout << "\n";
        }
    }
};
}
int main() {
    build_rules();
    assert(single_rules.size()==370);
    assert(words[1]=="D" && words[7]=="UC" && words[2]=="U" && words[3]=="DC");
#ifdef REVERSE_RULES
    reverse(single_rules.begin(),single_rules.end());
#endif
    Check<false>{}.run();
    Check<true>{}.run();
}
