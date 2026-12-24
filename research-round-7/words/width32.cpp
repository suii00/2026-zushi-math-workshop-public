// Streaming closure on the branching vertices. Each nonbranching chain has
// finite length once branching vertices have been removed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Bits = __uint128_t;
using Mask = uint64_t;
using Words = std::vector<Bits>;
struct Edge {int v,c,d;};
using Graph = std::vector<std::vector<Edge>>;
using Future = std::array<Mask,4>;
int len(Bits q) {
    Mask low=q,high=q>>64;
    return high ? (127-__builtin_clzll(high))/2 : (63-__builtin_clzll(low))/2;
}
Bits mark(int n) {return Bits(1)<<(2*n);}
Bits moveFrame(Bits q,int n,int d) {
    Mask body=q, even=static_cast<Mask>(mark(n)-1)&UINT64_C(0x5555555555555555);
    // Subtract d separately on each pair (mod 4); carry never crosses pairs.
    Mask flip=d&1 ? (~body&even) : 0;
    if(d&2)flip^=even;
    return q ^ (d&1?even:0) ^ (flip<<1);
}
void futures(const Graph& g,int u,int f,int t,int h,Future w,std::vector<Future>& out) {
    if(t==h){out.push_back(w);return;}
    for(auto e:g[u]) {
        auto next=w;next[(f+e.c)%4]|=Mask(1)<<t;
        futures(g,e.v,(f+e.d)%4,t+1,h,next,out);
    }
}
bool viable(Bits word,int n,int k,const std::vector<Future>& paths) {
    for(const auto& path:paths) {
        Mask after=~Mask(0), letters=word;
        int j=0;
        for(;j<n;++j,letters>>=2){
            Mask available=after&path[letters&3];
            if(!available)break;
            int t=__builtin_ctzll(available);
            if(t>k-n+2*j)break;
            after=~Mask(0)<<(t+1);
        }
        if(j==n)return true;
    }
    return false;
}
void unique(Words& row) {
    std::sort(row.begin(),row.end());row.erase(std::unique(row.begin(),row.end()),row.end());
}
// Save reversed digits, matching the independently replayable legacy format.
Bits reversed(Bits q) {
    int n=len(q); Bits r=mark(n);
    for(int j=0;j<n;++j) {r|=(q&3)<<(2*(n-1-j));q>>=2;}
    return r;
}
std::string hex(Bits q) {
    std::string s; const char* digits="0123456789abcdef";
    do {s+=digits[int(q&15)];q>>=4;}while(q);
    std::reverse(s.begin(),s.end());return s;
}
int main(int argc,char**argv) {
    if(argc!=4) return 2;
    std::ifstream in(argv[1]);int n,m;
    if(!(in>>n>>m)||n<1||m<1) return 2;
    int k=std::stoi(argv[2]);if(k<1||k>32) return 2;
    Graph g(n);
    for(int i=0,u,v,c,d;i<m;++i) {
        if(!(in>>u>>v>>c>>d)||u<0||u>=n||v<0||v>=n||c<0||c>3||d<0||d>3)return 2;
        g[u].push_back({v,c,d});
    }
    std::vector<int> indeg(n),order,cuts;
    for(int u=0;u<n;++u) {
        if(g[u].empty())return 2;
        if(g[u].size()>1)cuts.push_back(u);
        else if(g[g[u][0].v].size()==1)++indeg[g[u][0].v];
    }
    for(int u=0;u<n;++u)if(!indeg[u]&&g[u].size()==1)order.push_back(u);
    for(size_t at=0;at<order.size();++at) {
        int v=g[order[at]][0].v;
        if(g[v].size()==1&&!--indeg[v])order.push_back(v);
    }
    if(order.size()+cuts.size()!=g.size())throw std::runtime_error("uncut cycle");
    std::vector<std::vector<Future>> paths(n);
    for(int u=0;u<n;++u)futures(g,u,0,0,2*k-1,{},paths[u]);
    std::vector<Words> pending(n),seen(n),fresh(n);
    for(const auto& edges:g)for(auto e:edges)pending[e.v].push_back(moveFrame(4+e.c,1,e.d));
    uint64_t evaluated=0, checked=0;
    auto step=[&](int u,Bits q) {
        int size=len(q);++evaluated;
        for(auto e:g[u]) {
            if(int(q&3)==e.c){
                if(size==1)throw std::runtime_error("empty queue reached");
                pending[e.v].push_back(moveFrame(q>>2,size-1,e.d));++checked;
            }
            if(size<k){
                Bits r=mark(size+1)|(q&(mark(size)-1))|(Bits(e.c)<<(2*size));
                pending[e.v].push_back(moveFrame(r,size+1,e.d));++checked;
            }
        }
    };
    for(int sweep=0;;++sweep) {
        for(int u:cuts) {for(auto q:fresh[u])step(u,q);fresh[u].clear();}
        for(int u:order) {
            Words row;row.swap(pending[u]);unique(row);
            for(auto q:row)if(viable(q,len(q),k,paths[u]))step(u,q);
        }
        uint64_t delta=0,total=0;
        for(int u:cuts) {
            Words row;row.swap(pending[u]);unique(row);
            Words novel;
            std::set_difference(row.begin(),row.end(),seen[u].begin(),seen[u].end(),std::back_inserter(novel));
            for(auto q:novel)if(viable(q,len(q),k,paths[u]))fresh[u].push_back(q);
            Words combined;
            combined.reserve(seen[u].size()+fresh[u].size());
            std::merge(seen[u].begin(),seen[u].end(),fresh[u].begin(),fresh[u].end(),std::back_inserter(combined));
            seen[u].swap(combined);delta+=fresh[u].size();total+=seen[u].size();
        }
        std::cout<<"sweep "<<sweep<<" new "<<delta<<" cuts "<<total<<std::endl;
        if(!delta)break;
    }
    std::ofstream cert(argv[3]);cert<<"fifo-cuts-v1 "<<k<<' '<<n<<'\n';
    for(int u:cuts){
        for(auto& q:seen[u])q=reversed(q);
        std::sort(seen[u].begin(),seen[u].end());
        cert<<u<<' '<<seen[u].size()<<'\n';
        for(auto q:seen[u])cert<<hex(q)<<'\n';
    }
    cert.close(); if(!cert) return 2;
    std::cout<<"width "<<k<<" vertices "<<n<<" state_visits "<<evaluated<<" moves "<<checked<<" completion false\n";
}
