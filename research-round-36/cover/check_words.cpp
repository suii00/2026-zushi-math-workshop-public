// Independent construction of boundary words by slots before and after
// visible moves. Compare the entire relation with the previous implementation.
#include "../../research-round-35/counter/words.hpp"

namespace {
set<string> padded(const string& w,size_t bound) {
    vector<string> pieces={"DC"};
    for(char ch:w) {
        pieces.push_back(ch=='C'?"CD":"DC");
        pieces.emplace_back(1,ch);
        pieces.push_back(ch=='C'?"DC":"CD");
    }
    set<string> current={""};
    for(const auto& p:pieces) {
        set<string> next;
        for(string x:current) {
            if(p.size()==1) {
                if(x.size()<bound) next.insert(x+p);
            } else {
                for(;x.size()<=bound;x+=p) next.insert(x);
            }
        }
        current.swap(next);
    }
    return current;
}

void compare() {
    array<set<string>,W> lhs,rhs;
    Count l=0,r=0;
    for(int k=0;k<W;k++) {
        lhs[k]=padded(words[k],10);
        rhs[k]=padded(words[k],6);
        add_count(l,lhs[k].size()); add_count(r,rhs[k].size());
        assert(lhs[k]==expand(words[k],10));
        assert(rhs[k]==expand(words[k],6));
    }
    // Choose a subset of positions of the parent before reading the child.
    set<Triple> expected;
    for(int i=0;i<W;i++) for(const string& x:lhs[i]) {
        assert(x.size()<=10);
        const unsigned end=1u<<x.size();
        for(unsigned mask=0;mask<end;mask++) {
            size_t used=popcount(mask);
            if(used>6 || x.size()-used>4) continue;
            for(int j=0;j<W;j++) for(const string& y:rhs[j]) {
                if(y.size()!=used) continue;
                size_t next=0;
                string z;
                for(size_t k=0;k<x.size();k++) {
                    if(!(mask&(1u<<k))) { z+=x[k]; continue; }
                    char a=x[k], b=y.at(next++);
                    if(a=='D' && b=='D') z+='U';
                    else if(a=='D' && b=='C') z+='L';
                    else if(!((a=='D' && b=='L') || (a=='L' && b=='D') ||
                              (a=='C' && b=='U') || (a=='U' && b=='C'))) {
                        z+='?';
                        break;
                    }
                }
                auto it=find(words.begin(),words.end(),z);
                if(it!=words.end()) expected.insert({int(it-words.begin()),i,j});
            }
        }
    }
    build_rules();
    set<Triple> actual(single_rules.begin(),single_rules.end());
    assert(actual==expected);
    cout<<"expanded "<<l<<" "<<r<<", rules "<<actual.size()<<"\n";
}
}

int main() { compare(); }
