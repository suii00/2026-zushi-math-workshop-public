// Assign one ternary block of length L per source symbol. Colour names are
// canonicalised when first used, and forbidden squares are rejected online.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
const std::string seed="abcacdcbcdcadcdbdabacabadbabcbdbcbacbcdcacbabd"
                       "abacadcbcdcacdbcbacbcdcacdcbdcdadbdcbca";
struct Search {
    int width, offset, cap, best=0, n=0;
    uint64_t steps=0;
    std::array<std::string,4> code{}, witness{};
    std::array<int,1600> sums{};
    bool append(char c) {
        int v = c=='a'?1:c=='b'?2048:0;
        ++n;sums[n]=sums[n-1]+v;
        for(int h=2;2*h<=n;++h)
            if(sums[n]+sums[n-2*h]==2*sums[n-h])return false;
        return true;
    }
    void visit(int pos,int colors) {
        ++steps;
        if(pos>best){best=pos;witness=code;}
        if(pos==cap)return;
        int key=seed[offset+pos]-'a',old=n;
        if(code[key].empty()) {fresh(pos,key,colors);return;}
        for(char c:code[key]) if(!append(c)){n=old;return;}
        visit(pos+1,colors);n=old;
    }
    void fresh(int pos,int key,int colors) {
        if(int(code[key].size())==width){visit(pos+1,colors);return;}
        for(int k=0;k<std::min(3,colors+1);++k) {
            char c='a'+k;code[key].push_back(c);
            if(append(c))fresh(pos,key,std::max(colors,k+1));
            --n;code[key].pop_back();
        }
    }
};
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    Search s{std::stoi(argv[1]),std::stoi(argv[2]),std::stoi(argv[3])};
    if(s.width<1||s.width>16||s.offset<0||s.cap<1||s.cap+s.offset>int(seed.size()))return 2;
    s.visit(0,0);
    std::cout<<"width "<<s.width<<" offset "<<s.offset<<" best_symbols "<<s.best<<" prefixes "<<s.steps<<" images";
    for(const auto& w:s.witness)std::cout<<' '<<(w.empty()?"-":w);
    std::cout<<'\n';
}
