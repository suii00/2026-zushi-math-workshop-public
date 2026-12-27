// One firing with arbitrary eligibility, and several firings with literal tests.
// Exhaust permutations of the labelled moves, ignoring the constructive proof.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

namespace {
struct Op {
    int in, out, yes, no;
    bool legal(int s) const {
        return ((in|yes)&s)==(in|yes) && !((no|out)&s);
    }
    int after(int s) const {return (s^in)|out;}
};

void one_firing(int n) {
    int size=1<<n;
    long long domains=0,passing=0;
    for(int p=0;p<size;p++) for(int q=1;q<size;q++) if(!(p&q)) {
        vector<int> c;
        for(int x=0;x<size;x++) if(Op{p,q,0,0}.legal(x)) c.push_back(x);
        unsigned bound=1u<<c.size();
        for(unsigned mask=1;mask<bound;mask++) {
            ++domains;
            array<bool,32> ready{};
            for(unsigned i=0;i<c.size();i++) ready[c[i]]=(mask>>i)&1u;
            auto check=[&] {
                for(int s=0;s<size;s++) for(int a=s;a;a=(a-1)&s) {
                    int x=s^a;
                    if(!ready[x]) continue;
                    int b=(x^p)|q;
                    if(ready[s] && !(((s^p)|q)^a^b) && !(a&b)) continue;
                    if((s&b)!=b) return false;
                    int t=s^b;
                    if(ready[t] && ((t^p)|q)==a) continue;
                    // The firing cannot be last since the output is nonempty.
                    return false;
                }
                return true;
            };
            bool ok=check();
            assert(ok==(has_single_bit(unsigned(q)) && mask==bound-1));
            passing+=ok;
        }
    }
    cout<<"points "<<n<<" domains "<<domains<<" pass "<<passing<<'\n';
}

// Original order R_a, path, R_b. Every permutation with R_b before R_a
// is allowed. All orders have the same total change if legal.
bool reversed(int s,const vector<Op>& path,unsigned remaining,int a,int b,int phase) {
    if(!remaining && phase==2) return true;
    if(phase<2) {
        int r=phase==0?b:a;
        if((r&s)==r && reversed(s^r,path,remaining,a,b,phase+1)) return true;
    }
    for(unsigned k=remaining;k;k&=k-1) {
        auto op=path[countr_zero(k)];
        if(op.legal(s) && reversed(op.after(s),path,remaining^(k&-k),a,b,phase))
            return true;
    }
    return false;
}

void checks(int n,int width,bool forward) {
    int size=1<<n;
    vector<Op> rules,path;
    for(int p=0;p<size;p++) {
        for(int q=1;q<size;q*=2) if(!(p&q)) rules.push_back({p,q,0,0});
        rules.push_back({p,0,0,0});
        for(int k=1;k<size;k++) if(!(p&k)) {
            if(forward||has_single_bit(unsigned(k))) rules.push_back({p,0,k,0});
            if(!forward||has_single_bit(unsigned(k))) rules.push_back({p,0,0,k});
        }
    }
    uint64_t tests=0,mixed=0;
    auto search=[&](auto&& self,int s,int t,unsigned kinds) -> void {
        if(path.size()==unsigned(width)) {
            for(int a=size-1-s;a;a=(a-1)&(size-1-s))
                for(int b=t;b;b=(b-1)&t) {
                    ++tests;
                    mixed+=kinds==7;
                    assert(reversed(s|a,path,(1u<<width)-1,a,b,0));
                }
            return;
        }
        for(auto op:rules) if(op.legal(t)) {
            path.push_back(op);
            self(self,s,op.after(t),kinds|(op.out?1:op.yes?2:op.no?4:0));
            path.pop_back();
        }
    };
    for(int s=0;s<size-1;s++) search(search,s,s,0);
    cout<<"points "<<n<<" moves "<<width<<" forward "<<forward
        <<" tests "<<tests<<" all three "<<mixed<<'\n';
}
} // namespace

int main() {
    for(int n=1;n<=5;n++) one_firing(n);
    for(bool f:{false,true}) {
        checks(3,5,f);
        checks(4,3,f);
    }
    vector<Op> path={{0,0,0,6},{0,2,0,0},{0,0,3,0}};
    int t=5^4;
    for(auto op:path) {assert(op.legal(t));t=op.after(t);}
    assert((t^1)==2);
    assert(!reversed(5,path,7,4,1,0));
    cout<<"two double tests fail\n";
}
