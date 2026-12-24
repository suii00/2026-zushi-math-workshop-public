// Group cuts by their exact left and right neighborhoods through half length 64.
// Each class pair has the same crossing factors up to that length, even at
// the ends (truncated neighborhoods have their actual length).
#include "join06.hpp"
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <utility>

struct Group {
    std::vector<int> cuts, children;
};
using Layer=std::vector<Group>;
using Tree=std::vector<Layer>;

Tree tree(const std::string& w, bool left, const std::vector<int>& limits) {
    int n=w.size();
    Tree levels(1,Layer(1));
    auto& root=levels[0][0].cuts;root.resize(n+1);
    std::iota(root.begin(),root.end(),0);
    for(int h:limits) {
        int k=2*h-1;
        Layer next;
        for(auto& g:levels.back()) {
            std::map<std::string,int> ids;
            for(int cut:g.cuts) {
                std::string key=left?w.substr(std::max(0,cut-k),std::min(cut,k)):w.substr(cut,k);
                auto [it,inserted]=ids.try_emplace(std::move(key),next.size());
                if(inserted){g.children.push_back(it->second);next.emplace_back();}
                next[it->second].cuts.push_back(cut);
            }
        }
        levels.push_back(std::move(next));
    }
    return levels;
}

// For a nonempty bridge, each newly possible square contains a bridge symbol.
Witness first_bridge_bad(const Piece& left,const Piece& middle,const Piece& right,
                         int i,int j,int lo,int hi) {
    int m=middle.word.size();
    if(!m)return first_bad(left,right,i,j,lo,hi);
    int size=i+m+int(right.word.size())-j;
    auto prefix=[&](int t){
        if(t<=i)return left.prefix[t];
        if(t<=i+m)return left.prefix[i]+middle.prefix[t-i];
        return left.prefix[i]+middle.prefix[m]+right.prefix[j+t-i-m]-right.prefix[j];
    };
    for(int h=lo;h<=std::min(hi,size/2);++h){
        int first=std::max(0,i-2*h+1),last=std::min(i+m-1,size-2*h);
        for(int k=first;k<=last;++k)
            if(prefix(k)+prefix(k+2*h)==2*prefix(k+h))return {h,k};
    }
    return {0,0};
}

int main(int argc,char**argv) {
    if(argc!=3 && argc!=4 && argc!=5)
        throw std::runtime_error("reference --self-check | reference variant(0..11) survivor [bridge]");
    const std::string bridge=argc==5?argv[4]:"";
    if(bridge.size()>16||bridge.find_first_not_of("abc")!=std::string::npos)throw std::runtime_error("bad bridge");
    int m=bridge.size();
    std::ifstream in(argv[1]);std::string w;in>>w;
    if(w.size()!=25379||w.find_first_not_of("abc")!=std::string::npos)
        throw std::runtime_error("expected the official 25379-letter word");
    if(argc==3) {
        if(std::string(argv[2])!="--self-check")throw std::runtime_error("expected --self-check");
        std::string source=w.substr(0,20),perm="abc";int cases=0;
        do {
            std::string v=source;for(char& c:v)c=perm[c-'a'];
            for(int flip=0;flip<2;++flip) {
                Piece left(source),right(v);
                for(std::string bridge:{std::string(""),std::string("a"),std::string("b"),std::string("c")}) {
                    Piece mid(bridge);
                    for(int i=0;i<=20;++i)for(int j=0;j<=20;++j) {
                        if(i+int(bridge.size())<=j)continue;
                        auto candidate=source.substr(0,i)+bridge+v.substr(j);
                        int actual=0, start=0;
                        for(int h=2;!actual && 2*h<=int(candidate.size());++h)
                            for(int k=0;k+2*h<=int(candidate.size());++k) {
                                auto l=candidate.substr(k,h),r=candidate.substr(k+h,h);
                                std::sort(l.begin(),l.end());std::sort(r.begin(),r.end());
                                if(l==r){actual=h;start=k;break;}
                            }
                        auto check=first_bridge_bad(left,mid,right,i,j,2,1000000000);
                        if(check.half!=actual || (actual && check.start!=start))
                            throw std::logic_error("literal block check disagreed");
                        ++cases;
                    }
                }
                std::reverse(v.begin(),v.end());
            }
        } while(std::next_permutation(perm.begin(),perm.end()));
        std::cout<<"full-block sorting agrees on "<<cases<<" eligible 20-letter cuts\n";
        return 0;
    }
    int variant=std::stoi(argv[2]);
    if(variant<0||variant>11)throw std::runtime_error("bad variant");
    std::string permutation="abc",image=w;
    for(int i=0;i<variant/2;++i)std::next_permutation(permutation.begin(),permutation.end());
    for(char& c:image)c=permutation[c-'a'];
    if(variant%2)std::reverse(image.begin(),image.end());
    const std::vector<int> limits{2,4,8,16,32,64};
    Tree left=tree(w,true,limits),right=tree(image,false,limits);
    Piece lword(w),middle(bridge),rword(image);
    std::vector<std::pair<int,int>> active{{0,0}};
    uint64_t covered=0, tested=0, longest=0;
    for(size_t depth=0;depth<limits.size();++depth) {
        std::vector<std::pair<int,int>> next;
        uint64_t tried=0;
        for(auto [li,ri]:active) {
            for(int a:left[depth][li].children)for(int b:right[depth][ri].children) {
                const auto &ls=left[depth+1][a].cuts,&rs=right[depth+1][b].cuts;
                // Sorted lists: if this representative fails i+bridge_length>j, all do.
                int i=ls.back(),j=rs.front();
                if(i+m<=j)continue;
                ++tried;
                auto bad=first_bridge_bad(lword,middle,rword,i,j,depth?limits[depth-1]+1:2,limits[depth]);
                if(!bad.half){next.emplace_back(a,b);continue;}
                longest=std::max<uint64_t>(longest,bad.half);
                // Count the represented eligible pairs exactly via two pointers.
                size_t nr=0;
                for(int cut:ls){while(nr<rs.size() && rs[nr]<cut+m)++nr;covered+=nr;}
            }
        }
        active=std::move(next);
        std::cout<<"variant="<<variant<<" half="<<limits[depth]<<" tested_classes="<<tried
                 <<" active_classes="<<active.size()<<" rejected_cuts="<<covered<<'\n'<<std::flush;
    }
    for(auto [a,b]:active)for(int i:left.back()[a].cuts)for(int j:right.back()[b].cuts) {
        if(i+m<=j)break;
        ++tested;
        auto bad=first_bridge_bad(lword,middle,rword,i,j,limits.back()+1,1000000000);
        if(!bad.half) {
            auto joined=w.substr(0,i)+bridge+image.substr(j);
            std::ofstream file(argv[3]);file<<joined<<'\n';
            if(!file)throw std::runtime_error("cannot save survivor");
            std::cout<<"SURVIVOR length="<<joined.size()<<" cuts="<<i<<','<<j<<" variant="<<variant<<'\n';
            return 0;
        }
        longest=std::max<uint64_t>(longest,bad.half);
    }
    uint64_t n=w.size(), expected=0;
    for(uint64_t i=0;i<=n;++i)expected+=std::min(n+1,i+m);
    if(covered+tested!=expected)throw std::logic_error("incomplete cut coverage");
    std::cout<<"COMPLETE variant="<<variant<<" total="<<expected<<" exact_after_64="<<tested
             <<" bridge="<<(bridge.empty()?"none":bridge)<<" largest_first_half="<<longest<<" survivors=0\n";
}
