// A closed family of lower bounds for rooted trees in the component game.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using namespace std;
#if CHECK_CACTUS_DENSE == 13
constexpr int W = 20, size_weight = 3, peg_weight = 13, floor_value = -42, cap = 13;
#elif defined(CHECK_CACTUS_DENSE)
static_assert(CHECK_CACTUS_DENSE == 2 || CHECK_CACTUS_DENSE == 4);
constexpr int W = 19, size_weight = 1, peg_weight = CHECK_CACTUS_DENSE, floor_value = -13, cap = 7;
#elif defined(CHECK_CACTUS_PARITY)
constexpr int W = 19, size_weight = 10, peg_weight = 51, floor_value = -163, cap = 82;
#elif defined(CHECK_TREE_OPTIMAL)
constexpr int W = 19, size_weight = 6, peg_weight = 31, floor_value = -99, cap = 50;
#else
constexpr int W = 16, size_weight = 1, peg_weight = 5, floor_value = -16, cap = 8;
#endif
constexpr int S = 2*W, N = S+6, missing = -1000;
const array<string,W> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC",
    "UD", "UL", "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC",
#ifdef CHECK_TREE_OPTIMAL
    "DDD", "DUC", "DLL",
#endif
#if CHECK_CACTUS_DENSE == 13
    "UX",
#endif
};
const array<pair<string,string>,N-S> saved = {{
    {"D","U_"}, {"D","UC"}, {"D","UCU_"},
    {"U_","DD"}, {"U_","DL"}, {"U_","DL_"}
}};
array<int,W> fee;
array<pair<int,int>,N-S> slots;

int index_of(string s) {
    bool empty_root = s.ends_with('_');
    if (empty_root) s.pop_back();
    auto it = find(words.begin(), words.end(), s);
    assert(it != words.end());
    return 2*static_cast<int>(it-words.begin())+empty_root;
}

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
using Double = array<int,5>; // output, A1,A2, B1,B2
vector<Triple> single_rules;
vector<Double> double_rules;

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
    else if (pair != "DX" && pair != "CU" && pair != "DL" && pair != "LD" && pair != "UC") return;
    join(a.substr(1),b.substr(1),c,i,j,rules);
}

void build_rules() {
    array<set<string>,W> left, right;
    for (int i = 0; i < W; ++i) {
        left[i] = expand(words[i],10);
        right[i] = expand(words[i],6);
        for (char letter : words[i])
            fee[i] += letter == 'U' ? -peg_weight : letter == 'D' ? 0 : peg_weight;
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j)
        for (auto &a : left[i]) for (auto &b : right[j])
            join(a,b,"",i,j,rules);

    array<vector<pair<int,int>>,S> inputs;
    for (auto [k,i,j] : rules) {
        inputs[2*k].push_back({2*i+1,2*j});
        inputs[2*k].push_back({2*i,2*j+1});
        inputs[2*k+1].push_back({2*i+1,2*j});
    }
    for (int k = 0; k < S; ++k) for (auto [i,j] : inputs[k])
        single_rules.push_back({k,i,j});
    map<pair<int,int>,int> ids;
    for (int k = S; k < N; ++k) {
        auto [a,b] = saved[k-S];
        int x = index_of(a), y = index_of(b);
        slots[k-S] = minmax(x,y);
        ids.emplace(slots[k-S],k);
    }
    auto encode = [&](int x, int y) -> pair<int,int> {
        auto it = ids.find(minmax(x,y));
        if (it != ids.end()) return {it->second,-1};
        return minmax(x,y);
    };
    set<Double> pairs;
    for (int k = 0; k < N; ++k) {
        auto [i,j] = k < S ? pair{k,k} : slots[k-S];
        for (auto [x1,y1] : inputs[i]) for (auto [x2,y2] : inputs[j]) {
            auto [a,b] = encode(x1,x2);
            auto [c,d] = encode(y1,y2);
            if (b < 0 || d < 0) pairs.insert({k,a,b,c,d});
        }
    }
    double_rules.assign(pairs.begin(), pairs.end());
}

struct Profile {
    int t = 0;
    bool singleton = false;
#if CHECK_CACTUS_DENSE >= 4
    int odd = 0; // nominal residue modulo 8 or 26
#else
    bool odd = false; // nominal order parity, consulted only by the parity test
#endif
    array<int,N> v;
    Profile() { v.fill(missing); }
    int total(int i, int j) const {
        if (j < 0) return v[i];
        if (v[i] == missing || v[j] == missing) return missing;
        return v[i]+v[j];
    }
    void normalize() {
        for (int k = S; k < N; ++k) {
            auto [i,j] = slots[k-S];
            v[k] = max(v[k],total(i,j));
        }
#if CHECK_CACTUS_DENSE == 13
        int ceiling = cap + odd % 13;
#else
        int ceiling = cap;
#endif
        for (int i = 0; i < N; ++i) {
            int scale = i < S ? 1 : 2;
            v[i] = v[i] < floor_value*scale ? missing : min(v[i],ceiling*scale);
        }
    }
    // Existence of a word with integer corrected score > threshold.
    bool good() const {
#ifdef CHECK_CACTUS_PARITY
        int threshold = odd ? 0 : 4;
#elif CHECK_CACTUS_DENSE == 4
        int threshold = odd == 0 ? 0 : -1;
#elif CHECK_CACTUS_DENSE == 13
        int threshold = odd < 4 ? odd : -1;
#else
        constexpr int threshold = 0;
#endif
        for (int i = 0; i < W; ++i)
            if (v[2*i] > fee[i]+threshold) return true;
        for (int k = S; k < N; ++k) {
            auto [i,j] = slots[k-S];
            if (v[k] > fee[i/2]+fee[j/2]+2*threshold) return true;
        }
        return false;
    }
};

Profile leaf() {
    Profile p;
    p.t = 1;
    p.singleton = true;
#if CHECK_CACTUS_DENSE == 13
    p.odd = 3;
#else
    p.odd = true;
#endif
    p.v[index_of("")] = p.v[index_of("DC")] = size_weight;
    p.v[index_of("D")] = p.v[index_of("D_")] = size_weight-peg_weight;
    p.normalize();
    return p;
}

Profile merge_at_root(const Profile &x, const Profile &y) {
    Profile z;
    z.t = x.t*(1-y.t);
#if CHECK_CACTUS_DENSE == 4
    z.odd = (x.odd + y.odd) % 8;
#elif CHECK_CACTUS_DENSE == 13
    z.odd = (x.odd + y.odd) % 26;
#else
    z.odd = x.odd != y.odd;
#endif
    int bonus = peg_weight*x.t*y.t;
    for (auto [k,i,j] : single_rules) {
        if (x.v[i] == missing || y.v[j] == missing) continue;
        z.v[k] = max(z.v[k], x.v[i]+y.v[j]+bonus);
    }
    for (auto [k,a,b,c,d] : double_rules) {
        int left = x.total(a,b), right = y.total(c,d);
        if (left == missing || right == missing) continue;
        int bound = left+right+2*bonus;
        if (k < S) bound = (bound+(bound>0))/2;  // ceil, also for negatives
        z.v[k] = max(z.v[k],bound);
    }
    z.normalize();
    return z;
}

bool weaker(const Profile &a, const Profile &b) {
    if (a.t != b.t) return false;
#ifdef CHECK_TREE_OPTIMAL
    if (a.singleton != b.singleton) return false;
#endif
#if defined(CHECK_CACTUS_PARITY) || CHECK_CACTUS_DENSE >= 4
    // Credit per individual score when changing a nominal residue.
#if CHECK_CACTUS_DENSE == 13
    int credit = min(4,(b.odd - a.odd + 26) % 26);
#else
    int credit = a.odd == b.odd ? 0 : (peg_weight == 4 ? 1 : 4);
#endif
    for (int i = 0; i < N; ++i)
        if (a.v[i] != missing && a.v[i] + (i < S ? credit : 2*credit) > b.v[i])
            return false;
#else
    for (int i = 0; i < N; ++i) if (a.v[i] > b.v[i]) return false;
#endif
    return true;
}
bool covers(const vector<Profile> &set, const Profile &z) {
    return any_of(set.begin(),set.end(),[&](auto &p) {return weaker(p,z);});
}

[[maybe_unused]] vector<Profile> find_family(const vector<Profile> &seeds, bool allow_singleton) {
    struct Candidate : Profile { int born; };
    vector<Candidate> current;
    for (auto &p : seeds) current.push_back({p,0});
    for (int round = 0; ; ++round) {
        auto next = current;
        bool changed = false;
        for (auto &x : current) for (auto &y : current) {
            if (x.born != round && y.born != round) continue;
            if (!allow_singleton && y.singleton) continue;
            auto z = merge_at_root(x,y);
            if (any_of(next.begin(),next.end(),[&](auto &p){return weaker(p,z);}))
                continue;
            erase_if(next,[&](auto &p){return weaker(z,p);});
            next.push_back({z,round+1});
            changed = true;
        }
        if (!changed) return {current.begin(),current.end()};
        current.swap(next);
    }
}
} // namespace

#if !defined(CHECK_TREE_OPTIMAL) && !defined(TREE_COST_LIBRARY)
int main() {
    build_rules();
    auto family = find_family({leaf()},true);
    cout << "rules " << single_rules.size() << " " << double_rules.size() << '\n';
    if (!covers(family,leaf())) return 1;
    size_t forced = 0;
    for (auto &x : family) {
        if (!x.good()) return 1;
        forced += x.t;
        for (auto &y : family)
            if (!covers(family,merge_at_root(x,y))) return 1;
    }
    cout << "profiles " << family.size() << " forced " << forced
         << " ordered pairs " << family.size()*family.size() << '\n';
}
#endif
