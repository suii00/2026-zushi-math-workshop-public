// The order bound for a prescribed hole. See HoleOrder.md.
#define HOLE_GRAPH_LIBRARY
#include "check_hole_small.cpp"
#include <cassert>
#ifdef NDEBUG
#error Keep assertions enabled
#endif

namespace order_bound {
constexpr int bound=11;
using U=unsigned;
using Count=long long;
U bit(int i){assert(i>=0&&i<bound);return 1u<<i;}

struct Graph {
    int n;
    U adj[bound]{};
    Graph(int size,const Row& rows):n(size){
        assert(2<=size&&size<=limit);
        for(int i=0;i<n;i++)adj[i]=rows[i];
    }
    U all()const{return (1u<<n)-1;}
    void join(int i,int j){
        assert(i!=j&&!(adj[i]&bit(j)));
        adj[i]|=bit(j);adj[j]|=bit(i);
    }
    int append(U to){
        assert(to&&!(to&~all())&&n<bound);
        int j=n++;
        while(to)join(j,take(to));
        return j;
    }
    bool connected(U s)const{
        if(!s)return false;
        U queue=bit(take(s));
        while(queue){
            U a=adj[take(queue)]&s;
            s^=a;queue|=a;
        }
        return !s;
    }
    int alpha(U s)const{
        if(!s)return 0;
        int best=-1;U next=0;
        for(U p=s;p;){
            U x=bit(take(p));
            U a=adj[std::countr_zero(x)]&s;
            int d=std::popcount(a);
            if(d<2)return 1+alpha(s&~(x|a));
            if(d>best){best=d;next=x;}
        }
        U a=adj[std::countr_zero(next)];
        return std::max(alpha(s^next),1+alpha(s&~(next|a)));
    }
    // Enumerate every oriented legal jump until the visitor returns true.
    template<class Visitor>
    bool any(U s,Visitor visit)const{
        for(U p=s;p;){
            int v=take(p);
            U dest=adj[v]&~s;
            if(!dest)continue;
            for(U from=adj[v]&s;from;){
                U rest=s^bit(v)^bit(take(from));
                for(U q=dest;q;)if(visit(rest|bit(take(q))))return true;
            }
        }
        return false;
    }
    int best(U s,int *memo)const{
        if(memo[s])return memo[s];
        int value=0;
        any(s,[&](U p){value=std::max(value,best(p,memo));return false;});
        return memo[s]=value?value:std::popcount(s);
    }
    bool reaches(U s,int goal,bool *failed)const{
        if(failed[s]||std::popcount(s)<goal)return false;
        bool terminal=true;
        if(any(s,[&](U p){terminal=false;return reaches(p,goal,failed);}))return true;
        if(terminal)return true;
        failed[s]=true;
        return false;
    }
};

struct Tally {
    Count checks=0,eligible=0;
    void test(const Graph& g,int h){
        assert((g.n==10||g.n==11)&&g.connected(g.all()));
        ++checks;
        int a=g.alpha(g.all());
        // D>=4 requires 3F>=alpha and D<=n-alpha, hence 6<=alpha<=n-4.
        if(a<6||a>g.n-4)return;
        ++eligible;
        bool failed[1<<bound]{};
        if(!g.reaches(g.all()^bit(h),a-3,failed)){
            std::cerr<<"unresolved n "<<g.n<<" h "<<h<<" alpha "<<a;
            for(int i=0;i<g.n;i++)std::cerr<<" "<<g.adj[i];
            std::cerr<<std::endl;
            throw std::runtime_error("required terminal missing");
        }
    }
    void print(const char *name)const{
        std::cout<<name<<" "<<checks<<" eligible "<<eligible<<std::endl;
    }
};
Tally ten,leaves,connected_pair,singleton,split;

// K has 8 or 9 vertices. Every neighbour in K of an attachment must
// have D>=3 in K. All eligible nonempty attachment sets are used.
void extend(const Graph& k,U sites){
    for(U s=sites;s;s=(s-1)&sites){
        Graph l=k;
        int h=l.append(s);
        while(l.n<11)l.append(bit(h));
        leaves.test(l,h);
        for(U t=1;t<=k.all();++t){
            Graph g=k;
            int w=g.append(t);
            h=g.append(s|bit(w));
            if(k.n==8){
                ten.test(g,h);
                g.append(bit(w));
                singleton.test(g,h);
            }else connected_pair.test(g,h);
        }
    }
}
std::vector<Row> boards[limit+1];
void small(){
    boards[1].push_back(Row{});
    const int count[]={0,1,1,2,6,21,112,853,11117,261080};
    for(int n=2;n<=limit;n++){
        boards[n]=extend_graphs(n,boards[n-1]);
        assert(int(boards[n].size())==count[n]);
        Count sharp=0,closed=0,high=0,suitable=0;
        for(auto& row:boards[n]){
            Graph g(n,row);
            int memo[1<<limit]{};
            int a=g.alpha(g.all());U poor=0,good=0;
            for(int i=0;i<n;i++){
                int f=g.best(g.all()^bit(i),memo),d=a-f;
                assert(3*d<=n+1);
                if(3*d==n+1)++sharp;
                if(d>=3){poor|=bit(i);++high;}
                if(f>=2)good|=bit(i);
            }
            if(a>=3&&n<=8)for(int i=0;i<n;i++){
                assert((g.adj[i]|bit(i))&good);
                ++closed;
            }
            if(n>=8&&poor){
                U sites=0;
                for(int i=0;i<n;i++)if(!(g.adj[i]&~poor))sites|=bit(i);
                suitable+=std::popcount(sites);
                extend(g,sites);
            }
        }
        std::cout<<n<<" graphs "<<boards[n].size()<<" sharp "<<sharp
                 <<" closed "<<closed<<" high "<<high<<" sites "<<suitable<<std::endl;
    }
}

// A peripheral neighbour w of h separates off at least two vertices.
// R-w contains all other neighbours of h. Q meets R only at w.
void separated(){
    for(int u=2;u<=7;u++){
        int r=u+1,q=10-u;
        for(auto& row:boards[r]){
            Graph base(r,row);
            U cuts=0;
            for(int i=0;i<r;i++)if(!base.connected(base.all()^bit(i)))cuts|=bit(i);
            if(!cuts)continue;
            for(U possible=base.all()&~cuts;possible;){
                int w=take(possible);
                for(auto& other:boards[q])for(int glue=0;glue<q;glue++){
                    auto map=[&](int j){return j==glue?w:r+j-(j>glue);};
                    Graph g=base;g.n=r+q-1;
                    for(int i=0;i<q;i++)for(int j=0;j<i;j++)
                        if(other[i]&bit(j))g.join(map(i),map(j));
                    for(U s=cuts;s;s=(s-1)&cuts){
                        Graph z=g;
                        int h=z.append(s|bit(w));
                        split.test(z,h);
                    }
                }
            }
        }
    }
}
}
int main(){
    using namespace order_bound;
    small();
    ten.print("ten");leaves.print("leaves");
    connected_pair.print("pair");singleton.print("singleton");
    separated();split.print("separated");
}
