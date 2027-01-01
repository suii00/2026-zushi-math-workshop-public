// One rooted nine-vertex core. The first vertex is the entry.
// Tables and remaining role assignments come from check_nine_both.py.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Assertions required"
#endif

namespace {
using namespace std;
using U = uint64_t;
using Mask = uint32_t;

// D U UC UD UL DC DD UCU CU C L empty, in this order.
// Each lower letter has the following effect at a port:
// D slides to a hole, U adds a peg, C removes a pair, L removes one.
constexpr char first[] = "DUUUUDDUCCL";
constexpr int tail[] = {11,11,9,0,10,9,0,8,1,11,11};
constexpr int net[] = {0,1,-1,1,0,-2,0,0,-1,-2,-1,0};
constexpr Mask blank = 0xbbbbbbbbU;
constexpr int full = 511;
int adj[512];
int low(int x) { return x & -x; }

bool two[512];
bool four_ok(int s) {
    for (int z=s; z; z &= z-1) {
        int a=low(z);
        if (popcount(unsigned(adj[a]&s)) >= 2) return true;
        for (int b=adj[a]&s; b; b &= b-1) {
            int c=low(b), rest=s^a^c;
            if ((adj[a]|adj[c]) & (adj[low(rest)]|adj[rest^low(rest)]) & ~s)
                return true;
        }
    }
    return false;
}

U memo[1<<20];
bool solve(int s, Mask w, int refill, int goal);
bool play(int s, Mask w, int refill, int goal) {
    if (!refill && w==blank) return goal==1 ? s>0 && s<full : two[s];
    int upper=popcount(unsigned(s))+refill;
    for (int i=0; i<8; ++i) {
        int d=(w>>(4*i))&15U;
        assert(d<=11);
        upper+=net[d];
    }
    if (upper<goal) return false;
    for (int i=0; i<8; ++i) {
        int d=(w>>(4*i))&15U;
        if (d==11) continue;
        int a=2<<i;
        Mask next=w^(Mask(d^tail[d])<<(4*i));
        if (first[d]=='U') {
            if (!(s&a) && solve(s|a,next,refill,goal)) return true;
        } else if (s&a) {
            if (first[d]=='L') {
                if (solve(s^a,next,refill,goal)) return true;
            } else {
                for (int b=adj[a]&(first[d]=='D' ? ~s : s); b; b &= b-1)
                    if (solve(s^a^low(b),next,refill,goal)) return true;
            }
        }
    }
    if (refill && !(s&1) && solve(s|1,w,0,goal)) return true;
    if (upper>goal) {
        for (int z=s; z; z &= z-1) {
            int a=low(z);
            for (int b=adj[a]&s; b; b &= b-1)
                for (int c=adj[a]&~s; c; c &= c-1)
                    if (solve(s^a^low(b)^low(c),w,refill,goal)) return true;
        }
    }
    return false;
}

bool solve(int s, Mask w, int refill, int goal) {
    assert(0<=s && s<=full && (refill==0 || refill==1));
    assert(goal==1 || goal==4);
    // A nonzero key stores every field. A collision can only cause a miss.
    U key=(U(goal)<<42) | (U(refill)<<41) | (U(s)<<32) | U(w);
    U& slot=memo[(key*0x9e3779b97f4a7c15ULL)>>44];
    if ((slot>>1)==key) return slot&1;
    bool ok=play(s,w,refill,goal);
    slot=2*key+ok;
    return ok;
}

bool from_entry(Mask w, int op, int goal) {
    if (op==0) return solve(full^1,w,0,goal);
    for (int b=adj[1]; b; b &= b-1)
        if (solve(full^1^low(b),w,op-1,goal)) return true;
    return false;
}

array<vector<pair<int,int>>,8> options;
int role[8], rest[9];
// Return a mask of the entry operations for which a completion was found.
int choose(int j, Mask w, int score, int pending) {
    int result=0;
    if (j==8) {
        assert(score>=0);
        int goal=score>=2 ? 1 : 4;
        for (int i=0; i<3; ++i)
            if ((pending>>i&1) && from_entry(w,i,goal)) result|=1<<i;
        return result;
    }
    for (auto [digit,value]: options[role[j]]) {
        if (score+value+rest[j+1]<0) break;
        result |= choose(j+1,w|(Mask(digit)<<(4*j)),score+value,pending^result);
        if (result==pending) break;
    }
    return result;
}
} // namespace

int main() {
    for (auto& row: options) {
        int count;
        assert(cin>>count && count>0 && count<=8);
        for (int i=0; i<count; ++i) {
            int d,s;
            assert(cin>>d>>s && 0<=d && (d<=7 || d==11) && -3<=s && s<=3);
            row.emplace_back(d,s);
            if (i) assert(row[i-1].second>=s);
        }
    }
    for (int a=1; a<=full; a*=2)
        assert(cin>>adj[a] && adj[a]>0 && adj[a]<=full && !(adj[a]&a));
    for (int a=1; a<=full; a*=2)
        for (int b=adj[a]; b; b &= b-1) assert(adj[low(b)]&a);
    for (int s=0; s<full; ++s) {
        int size=popcount(unsigned(s));
        two[s]=size>4 || (size==4 && four_ok(s));
    }
    int tests;
    assert(cin>>tests && 0<tests && tests<=(1<<24));
    for (int i=0; i<tests; ++i) {
        int code;
        assert(cin>>code && 0<=code && code<(1<<24));
        for (int j=7; j>=0; --j) {
            role[j]=(code>>(3*j))&7;
            rest[j]=rest[j+1]+options[role[j]][0].second;
        }
        if (choose(0,0,0,7)!=7) cout<<"miss "<<code<<'\n';
    }
    cout<<"checked "<<tests<<'\n';
}
