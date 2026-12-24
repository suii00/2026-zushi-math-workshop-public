// Exact FIFO reachability on the normalized graph with the published lookahead.
// A language of equal-length queues is a four-way trie. Intern identical suffix
// languages, including across context vertices, depths and fixpoint iterations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using Node = std::array<int,4>;
struct Hash {
    size_t operator()(const Node& a) const {
        uint64_t h=0x123456789abcdef0ULL;
        for (unsigned x:a) {h^=x;h*=11400714819323198485ULL;h^=h>>29;}
        return h;
    }
};
using Cache = std::unordered_map<uint64_t,int>;
struct Diagram {
    std::vector<Node> nodes{{},{}}; // 0 = empty language, 1 = singleton empty word
    std::unordered_map<Node,int,Hash> intern;
    Cache joins,meets,appends,shifts;
    int budget;
    size_t collections=0, peak=0;
    explicit Diagram(int limit):budget(limit){}
    int make(Node children) {
        if(children==Node{})return 0;
        auto it=intern.find(children);
        if(it!=intern.end()) return it->second;
        int id=nodes.size();
        if(id>=budget)throw std::runtime_error("intermediate trie budget exceeded");
        nodes.push_back(children);peak=std::max(peak,nodes.size());intern.emplace(children,id);
        return id;
    }
    int combine(int a,int b,bool meet) {
        if(a==b)return a;
        if(a>b)std::swap(a,b);
        if(!a)return meet?0:b;
        if(a==1)throw std::logic_error("mixed trie depths");
        auto& cache=meet?meets:joins;
        uint64_t key=(uint64_t(a)<<32)+b;
        auto it=cache.find(key);
        if(it!=cache.end())return it->second;
        Node x=nodes[a],y=nodes[b],out{};
        for(int c=0;c<4;++c)out[c]=combine(x[c],y[c],meet);
        int id=make(out);cache.emplace(key,id);return id;
    }
    int change(int a,int k,bool rotate) {
        if(!a || (rotate && (!k||a==1)))return a;
        Cache& cache=rotate?shifts:appends;
        uint64_t key=uint64_t(a)*4+k;
        auto it=cache.find(key);if(it!=cache.end())return it->second;
        Node out{};
        if(a==1) out[k]=1;
        else {
            auto x=nodes[a];
            for(int c=0;c<4;++c)
                out[rotate?(c-k+4)%4:c]=change(x[c],k,rotate);
        }
        int id=make(out);cache.emplace(key,id);return id;
    }
};
struct Edge {int v,c,d;};
using Graph=std::vector<std::vector<Edge>>;
using Word=std::vector<int>;
void futures(const Graph& g,int v,int shift,int horizon,Word& w,std::vector<Word>& out) {
    if(int(w.size())==horizon) {out.push_back(w);return;}
    for(auto e:g[v]){
        w.push_back((e.c+shift)%4);
        futures(g,e.v,(shift+e.d)%4,horizon,w,out);
        w.pop_back();
    }
}
// Earliest possible occurrence dominates all later choices for that letter.
int feasible(Diagram& d,const Word& w,int width,int n,int i,int pos,
             std::vector<std::vector<int>>& memo) {
    if(i==n)return 1;
    int& result=memo[i][pos];
    if(result>=0)return result;
    Node out{};
    for(int c=0;c<4;++c) {
        int j=pos;
        while(j<=width-n+2*i && w[j]!=c)++j;
        if(j<=width-n+2*i)out[c]=feasible(d,w,width,n,i+1,j+1,memo);
    }
    return result=d.make(out);
}
int main(int argc,char**argv) {
    if(argc!=4 && argc!=5)throw std::runtime_error("trie05 graph width node_budget [certificate]");
    int width=std::stoi(argv[2]);
    if(width<1||width>32)throw std::runtime_error("width out of tested domain");
    Diagram dag(std::stoi(argv[3]));
    std::ifstream in(argv[1]);int nv,ne;
    if(!(in>>nv>>ne))throw std::runtime_error("bad graph");
    Graph g(nv);
    for(int i=0;i<ne;++i){int u;Edge e;if(!(in>>u>>e.v>>e.c>>e.d))throw std::runtime_error("truncated graph");g.at(u).push_back(e);}
    using Matrix=std::vector<std::vector<int>>;
    Matrix allowed(nv,std::vector<int>(width+1)),reach=allowed,pending=allowed;
    // Rebuild only from live roots between iterations, when no temporary
    // node identifiers (including the feasible memo table) can survive.
    size_t next_gc=std::max(100000LL,dag.budget*7LL/10);
    auto compact=[&](bool force=false) {
        dag.peak=std::max(dag.peak,dag.nodes.size());
        if(!force && dag.nodes.size()<next_gc)return;
        std::vector<int> map(dag.nodes.size(),-1);map[0]=0;map[1]=1;
        std::vector<int> walk;
        for(auto* matrix:{&allowed,&reach})for(const auto& row:*matrix)
            walk.insert(walk.end(),row.begin(),row.end());
        while(!walk.empty()){
            int x=walk.back();walk.pop_back();
            if(map[x]!=-1)continue;
            map[x]=-2;
            for(int y:dag.nodes[x])walk.push_back(y);
        }
        Diagram kept(dag.budget);
        for(size_t x=2;x<map.size();++x)if(map[x]==-2){
            Node next=dag.nodes[x];
            for(int &y:next)y=map[y];
            map[x]=kept.make(next);
        }
        for(auto* matrix:{&allowed,&reach})for(auto& row:*matrix)for(int& id:row)id=map[id];
        kept.peak=dag.peak;kept.collections=dag.collections+1;
        dag=std::move(kept);
        next_gc=std::max<size_t>(dag.budget*7LL/10,dag.nodes.size()+std::max<size_t>(100000,dag.nodes.size()/2));
        next_gc=std::min<size_t>(next_gc,dag.budget*9LL/10);
    };
    for(int v=0;v<nv;++v) {
        compact();
        Word w;std::vector<Word> paths;
        futures(g,v,0,2*width-1,w,paths);
        for(auto& path:paths)for(int n=1;n<=width;++n){
            Matrix memo(n,std::vector<int>(2*width,-1));
            int id=feasible(dag,path,width,n,0,0,memo);
            allowed[v][n]=dag.combine(allowed[v][n],id,false);
        }
    }
    std::deque<std::pair<int,int>> todo;
    auto add=[&](int v,int n,int id) {
        id=dag.combine(id,allowed[v][n],true);
        int merged=dag.combine(id,reach[v][n],false);
        if(merged==reach[v][n])return;
        reach[v][n]=merged;
        if(!pending[v][n]) {todo.emplace_back(v,n);pending[v][n]=1;}
    };
    for(auto& edges:g)for(auto e:edges) add(e.v,1,dag.change(1,(e.c-e.d+4)%4,false));
    while(!todo.empty()){
        compact();
        auto [v,n]=todo.front();todo.pop_front();pending[v][n]=0;
        int id=reach[v][n];
        for(auto e:g[v]) {
            int pop=dag.nodes[id][e.c];
            if(pop){
                if(n==1){std::cout<<"completion\n";return 1;}
                add(e.v,n-1,dag.change(pop,e.d,true));
            }
            if(n<width)add(e.v,n+1,dag.change(dag.change(id,e.c,false),e.d,true));
        }
    }
    size_t last_intermediate=dag.nodes.size();
    if(argc==5) {
        for(auto& row:allowed)std::fill(row.begin(),row.end(),0);
        compact(true);
        std::ofstream file(argv[4]);
        file<<"fifo-trie-v1 "<<width<<' '<<nv<<' '<<dag.nodes.size()<<'\n';
        for(size_t id=2;id<dag.nodes.size();++id) {
            auto n=dag.nodes[id];file<<n[0]<<' '<<n[1]<<' '<<n[2]<<' '<<n[3]<<'\n';
        }
        for(auto& row:reach) {
            for(int n=1;n<=width;++n)file<<row[n]<<' ';
            file<<'\n';
        }
        if(!file)throw std::runtime_error("failed to save certificate");
    }
    std::vector<uint64_t> count(dag.nodes.size());count[1]=1;
    for(size_t i=2;i<count.size();++i)for(int child:dag.nodes[i])count[i]+=count[child];
    uint64_t states=0;
    std::vector<int> stack;
    for(auto& row:reach)for(int id:row)if(id){states+=count[id];stack.push_back(id);}
    std::unordered_set<int> used;
    while(!stack.empty()){
        int id=stack.back();stack.pop_back();
        if(id>1 && used.insert(id).second)for(int child:dag.nodes[id])stack.push_back(child);
    }
    std::cout<<"width="<<width<<" states="<<states<<" final_trie_nodes="<<used.size()
             <<" intermediate_nodes="<<last_intermediate<<" peak_nodes="<<dag.peak
             <<" collections="<<dag.collections<<" completion=false\n";
}
