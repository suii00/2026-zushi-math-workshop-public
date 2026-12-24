// Independent checker for the workshop's normalized context graph. The oldest
// letter is the MOST significant pair below the sentinel; each reachable
// state's future is checked against precomputed label masks in its own frame.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=uint64_t;
struct Edge{int target, label, shift;};
struct State{U queue;uint16_t vertex;};
using Future=std::array<U,4>;
using Graph=std::vector<std::vector<Edge>>;

void collect(const Graph& g,int node,int offset,int pos,int depth,Future mask,std::vector<Future>& out){
    if(pos==depth){out.push_back(mask);return;}
    for(auto edge:g[node]){
        auto next=mask;
        next[(edge.label+offset)%4]|=U(1)<<pos;
        collect(g,edge.target,(offset+edge.shift)%4,pos+1,depth,next,out);
    }
}

bool feasible(U queue,int size,int width,const std::vector<Future>& paths){
    for(const Future& f:paths){
        U remaining=~U(0);
        for(int i=1;i<=size;++i){
            int letter=(queue>>(2*(size-i)))&3;
            U choices=f[letter]&remaining;
            if(!choices)break;
            int pos=__builtin_ctzll(choices); // zero-based
            if(pos+1>width-size+2*i-1)break;
            if(i==size)return true;
            remaining=~U(0)<<(pos+1);
        }
    }
    return false;
}

U shift_frame(U queue,int size,int shift){
    U low=((U(1)<<(2*size))-1)&0x5555555555555555ULL;
    U high_flips=0;
    if(shift&1)high_flips=(~queue)&low;
    if(shift&2)high_flips^=low;
    return queue ^ ((shift&1)?low:0) ^ (high_flips<<1);
}

U scramble(U x){
    x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;
    x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);
}

int main(int argc,char**argv){
    if(argc!=4 && argc!=5)throw std::runtime_error("graph width hash_exponent [cut_certificate]");
    int width=std::stoi(argv[2]),bits=std::stoi(argv[3]);
    if(width<1||width>31||bits<10||bits>30)throw std::runtime_error("argument outside supported range");
    std::ifstream in(argv[1]); int vertices,edges;
    if(!(in>>vertices>>edges)||vertices<1||vertices>65535)throw std::runtime_error("bad graph");
    Graph graph(vertices);
    for(int i=0;i<edges;++i){
        int u,v,c,d;
        if(!(in>>u>>v>>c>>d)||u<0||u>=vertices||v<0||v>=vertices||c<0||c>3||d<0||d>3)throw std::runtime_error("bad edge");
        graph[u].push_back({v,c,d});
    }
    std::vector<std::vector<Future>> futures(vertices);
    for(int v=0;v<vertices;++v)collect(graph,v,0,0,2*width-1,{},futures[v]);
    U capacity=U(1)<<bits,states=0,processed=0,rejected=0;
    std::vector<U> queues(capacity);
    std::vector<uint16_t> nodes(capacity);
    std::vector<State> stack;
    auto add=[&](int node,U q,int size){
        U slot=scramble(q+(U(node)<<32))&(capacity-1);
        while(queues[slot]){
            if(nodes[slot]==node && queues[slot]==q)return;
            slot=(slot+1)&(capacity-1);
        }
        if(!feasible(q,size,width,futures[node])){++rejected;return;}
        if(states>=capacity*3/4)throw std::runtime_error("state budget reached");
        queues[slot]=q;nodes[slot]=node;stack.push_back({q,static_cast<uint16_t>(node)});++states;
    };
    for(auto& adj:graph)for(auto e:adj)add(e.target,shift_frame(4+e.label,1,e.shift),1);
    while(!stack.empty()){
        State s=stack.back();stack.pop_back();++processed;
        int n=(63-__builtin_clzll(s.queue))/2;
        for(auto e:graph[s.vertex]){
            if(int((s.queue>>(2*(n-1)))&3)==e.label){
                if(n==1){std::cout<<"completion\n";return 1;}
                U sentinel=U(1)<<(2*(n-1));
                add(e.target,shift_frame(sentinel|(s.queue&(sentinel-1)),n-1,e.shift),n-1);
            }
            if(n<width)add(e.target,shift_frame((s.queue<<2)|e.label,n+1,e.shift),n+1);
        }
    }
    // The independent verifier reconstructs all unary-context queues between
    // these cut vertices and rejects the certificate if an uncut cycle remains.
    if(argc==5){
        std::vector<std::vector<U>> cut_queues(vertices);
        for(U i=0;i<capacity;++i){
            if(queues[i] && graph[nodes[i]].size()>1)
                cut_queues[nodes[i]].push_back(queues[i]);
        }
        std::ofstream cert(argv[4]);
        cert<<"fifo-cuts-v1 "<<width<<' '<<vertices<<'\n';
        for(int v=0;v<vertices;++v){
            if(graph[v].size()<=1)continue;
            auto& words=cut_queues[v];
            std::sort(words.begin(),words.end());
            cert<<v<<' '<<words.size()<<'\n';
            for(U word:words)cert<<std::hex<<word<<'\n';
            cert<<std::dec;
        }
        cert.close();
        if(!cert)throw std::runtime_error("certificate write failed");
    }
    std::cout<<"{\"width\":"<<width<<",\"states\":"<<states<<",\"processed\":"<<processed
             <<",\"pruned\":"<<rejected<<",\"completion\":false,\"fixedpoint_complete\":true}\n";
}
