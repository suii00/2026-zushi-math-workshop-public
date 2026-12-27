// Classification by prescribed-hole losses. See HoleShift.md.
#define HOLE_GRAPH_LIBRARY
#include "check_hole_small.cpp"
#include <cassert>
#include <set>
#include <utility>
#ifdef NDEBUG
#error Keep assertions enabled
#endif

namespace shift {
using namespace std;
using M=unsigned;
constexpr int B=14;
constexpr int size_bound=1<<B;
M bit(int i){assert(0<=i&&i<B);return 1u<<i;}
M mask(int n){return (1u<<n)-1;}
struct Board {
    int n;
    M adj[B]{};
    Board(const Row& r,int size):n(size){
        for(int i=0;i<size;i++)adj[i]=r[i];
    }
    M full()const{return mask(n);}
    int append(M x){
        assert(x&&n<B&&(x&~full())==0);
        int k=n++;
        adj[k]=x;
        for(M s=x;s;)adj[take(s)]|=bit(k);
        return k;
    }
    bool connected(M s)const{
        if(!s)return false;
        M q=bit(take(s));
        while(q){
            M z=adj[take(q)]&s;s^=z;q|=z;
        }
        return !s;
    }
    int alpha(M s)const{
        if(!s)return 0;
        int v=-1,dmax=-1;
        for(M x=s;x;){
            int i=take(x),d=popcount(adj[i]&s);
            if(d<=1)return 1+alpha(s&~(bit(i)|adj[i]));
            if(d>dmax){dmax=d;v=i;}
        }
        s^=bit(v);return max(alpha(s),1+alpha(s&~adj[v]));
    }
    int win(M s,int *memo)const{
        if(memo[s])return memo[s];
        int f=0;
        for(M y=s;y;){
            int m=take(y);
            M targets=adj[m]&~s;
            if(!targets)continue;
            for(M sources=s&adj[m];sources;){
                M t=s^bit(m)^bit(take(sources));
                for(M p=targets;p;)f=max(f,win(t|bit(take(p)),memo));
            }
        }
        return memo[s]=f?f:popcount(s);
    }
    bool reaches(M s,int goal,unsigned *failed,unsigned id)const{
        if(popcount(s)<goal||failed[s]==id)return false;
        bool terminal=true;
        for(M y=s;y;){
            int m=take(y);
            M targets=adj[m]&~s;
            if(!targets)continue;
            for(M sources=s&adj[m];sources;){
                M t=s^bit(m)^bit(take(sources));
                terminal=false;
                for(M p=targets;p;)if(reaches(t|bit(take(p)),goal,failed,id))return true;
            }
        }
        if(!terminal)failed[s]=id;
        return terminal;
    }
    // Relabel the second board with glue_site identified with w.
    void glue(int w,const Row& row,int q,int glue_site){
        int old=n;
        auto map=[&](int i){return i==glue_site?w:old+i-(i>glue_site);};
        n+=q-1;assert(n<=B);
        for(int i=0;i<q;i++)for(M x=row[i];x;)adj[map(i)]|=bit(map(take(x)));
    }
    // The search compares all edges and nonedges before merging.
    bool same(const Board& b)const{
        assert(n==b.n);
        int mp[B]{};
        auto rec=[&](auto&& self,int i,M free)->bool{
            if(!free)return true;
            for(M p=free;p;){
                int v=take(p);
                if(popcount(adj[i])!=popcount(b.adj[v]))continue;
                int j=0;
                while(j<i&&(((adj[i]>>j)^(b.adj[v]>>mp[j]))&1)==0)++j;
                if(j<i)continue;
                mp[i]=v;
                if(self(self,i+1,free^bit(v)))return true;
            }
            return false;
        };
        return rec(rec,0,full());
    }
};
vector<Row> graphs[limit+1];
struct Entry {
    Board board;
    vector<int> loss;
    M holes(int d)const{
        M x=0;
        for(int v=0;v<board.n;v++)if(loss[v]>=d)x|=bit(v);
        return x;
    }
    M sites(int d)const{
        M y=0,x=holes(d);
        for(int v=0;v<board.n;v++)if(!(board.adj[v]&~x))y|=bit(v);
        return y;
    }
};
vector<Entry> atlas[B+1];
unsigned failed[size_bound],id;
void test(const Board& b,int h){
    assert(b.connected(b.full())&&b.n%2==0&&b.n>=10);
    int d=b.n/2-2;
    ++id;assert(id); // one failed-state cache per query
    int a=b.alpha(b.full());
    // The necessary inequalities 3F >= alpha and D <= n-alpha.
    if(2*a<3*d||a>b.n-d)return;
    if(b.reaches(b.full()^bit(h),a-d+1,failed,id))return;
    for(const auto& z:atlas[b.n])if(z.board.same(b))return;
    int memo[size_bound]{};
    vector<int> loss;
    for(int i=0;i<b.n;i++)loss.push_back(a-b.win(b.full()^bit(i),memo));
    assert(loss[h]>=d);
    atlas[b.n].push_back({b,loss});
}
void show(int n,int d,size_t expected){
    assert(atlas[n].size()==expected);
    size_t high=0,sites=0,options=0;
    for(auto& e:atlas[n]){
        if(e.holes(d)){
            high+=popcount(e.holes(d));sites+=popcount(e.sites(d));
            options+=mask(popcount(e.sites(d)));
            if(n>=10){
                assert(*max_element(e.loss.begin(),e.loss.end())==d);
                cout<<n;
                for(int i=0;i<n;i++)cout<<" "<<e.board.adj[i];
                cout<<" losses";
                for(int j:e.loss)cout<<" "<<j;
                cout<<" sites "<<e.sites(d)<<endl;
            }
        }
    }
    cout<<"atlas "<<n<<" size "<<atlas[n].size()<<" high "<<high<<" sites "<<sites<<" options "<<options<<" checks "<<id<<endl;
}
// Split G at h or, when h is a leaf, G-h at its neighbour.
void split(int n,bool leaf){
    assert(n==10);
    int total=n-1-leaf;
    for(int i=1;i<=total/2;i++){
        int r=total-i+1,q=i+1;
        for(auto& row:graphs[r])for(int w=0;w<r;w++)
            for(auto& other:graphs[q])for(int j=0;j<q;j++){
                Board b(row,r);
                b.glue(w,other,q,j);
                int h=leaf?b.append(bit(w)):w;
                test(b,h);
            }
    }
}
// Every neighbour of h is a cut vertex of the connected G-h.
void separated(){
    for(int u=2;u<=7;u++){
        int r=u+1,q=9-u;
        for(auto& row:graphs[r]){
            Board base(row,r);
            M cuts=0;
            for(int i=0;i<r;i++)if(!base.connected(base.full()^bit(i)))cuts|=bit(i);
            if(!cuts)continue;
            for(M possible=base.full()&~cuts;possible;){
                int w=take(possible);
                for(auto& other:graphs[q])for(int j=0;j<q;j++){
                    Board b=base;b.glue(w,other,q,j);
                    for(M s=cuts;s;s=(s-1)&cuts){
                        Board z=b;
                        int h=z.append(s|bit(w));
                        test(z,h);
                    }
                }
            }
        }
    }
}
// A large loss in the extended graph requires bad holes in its base.
void extend(int n,int m){
    int d=n/2-2;
    for(auto& e:atlas[m]){
        auto& b=e.board;
        if(n==10){
            M poor=e.holes(d);
            for(M t=poor;t;t=(t-1)&poor){
                Board x=b;int w=x.append(t);
                int h=x.append(bit(w));
                test(x,h);
            }
        }
        M sites=e.sites(d-1);
        for(M s=sites;s;s=(s-1)&sites){
            if(n>10){
                Board x=b;int h=x.append(s);
                while(x.n<n)x.append(bit(h));
                test(x,h);
            }
            for(M t=1;t<=b.full();t++){
                Board x=b;int w=x.append(t);
                int h=x.append(s|bit(w));
                while(x.n<n)x.append(bit(w));
                test(x,h);
            }
        }
    }
}
using Pair=pair<int,int>;
set<Pair> env[2][B+1];

// With one forbidden neighbour the second order statistic suffices.
Pair profile(const Board& b,const vector<int>& loss,int v){
    vector<int> z;
    for(M p=b.adj[v];p;)z.push_back(loss[take(p)]);
    sort(z.begin(),z.end());
    return {z[0],z.size()>1?z[1]:z[0]};
}
// Only maximal elements in the product order are needed.
void insert(set<Pair>& s,int a,int b){
    for(auto [c,d]:s)if(c>=a&&d>=b)return;
    erase_if(s,[&](Pair t){return t.first<=a&&t.second<=b;});
    s.insert({a,b});
}
void load(){
    graphs[1].push_back({});
    const int counts[]={0,1,1,2,6,21,112,853,11117,261080};
    for(int n=2;n<=9;n++){
        graphs[n]=extend_graphs(n,graphs[n-1]);
        assert(int(graphs[n].size())==counts[n]);
        for(auto& row:graphs[n]){
            Board b(row,n);
            int memo[1<<limit]{};
            int a=b.alpha(b.full());
            vector<int> loss;
            for(int i=0;i<n;i++)loss.push_back(a-b.win(b.full()^bit(i),memo));
            assert(3*(*max_element(loss.begin(),loss.end()))<=n+1);
            if(n>=8&&*max_element(loss.begin(),loss.end())>=(n==8?2:3))
                atlas[n].push_back({b,loss});
            for(int i=0;i<n;i++){
                auto [z,w]=profile(b,loss,i);
                insert(env[0][n],loss[i],z);
                insert(env[1][n],loss[i],w);
            }
        }
        for(int e:{0,1}){
            cout<<"n "<<n<<" skip "<<e;
            for(auto [a,b]:env[e][n])cout<<" ("<<a<<","<<b<<")";
            cout<<endl;
        }
    }
    for(int e:{0,1})env[e][10].insert({3,3});
}
// Give floor(k/2) of the components a hole next to the contact.
int combine(const vector<Pair>& z){
    int a=0;
    vector<int> delta;
    for(auto [first,second]:z){a+=first;delta.push_back(second-first);}
    sort(delta.begin(),delta.end());
    for(size_t i=0;i<z.size()/2;i++)a+=delta[i];
    return a;
}
void survey(){
    int exceptions=0;
    for(int n:{12,14})for(int k=2;2*k<=n-2;k++){
        int mx=0;
        vector<Pair> z;
        auto rec=[&](auto&& self,int left)->void{
            int j=int(z.size());
            if(j==k){
                int val=combine(z);
                mx=max(mx,val);
                if(1+val>=n/2-2){
                    ++exceptions;
                    const vector<Pair> special={{2,1},{1,0},{1,0}};
                    assert(n==12&&k==3&&z==special);
                    cout<<"exception "<<n<<" "<<k<<" ";
                    for(auto [a,b]:z)cout<<"("<<a<<","<<b<<")";
                    cout<<endl;
                }
                return;
            }
            int skip=(j==0?k%2:0);
            for(int r=2;r+2*(k-j-1)<=left;r++){
                assert(!env[skip][r+skip].empty());
                for(auto p:env[skip][r+skip]){
                    z.push_back(p);self(self,left-r);z.pop_back();
                }
            }
        };
        rec(rec,n-2);
        cout<<"adj "<<n<<" "<<k<<" "<<mx<<endl;
    }
    assert(exceptions==1);
    for(int r=2;r<=5;r++){
        int mx=0;
        for(auto p:env[0][r])for(auto q:env[0][11-r])mx=max(mx,combine({p,q}));
        assert(mx<=2);
        cout<<"hole 12 "<<r<<" "<<mx<<endl;
    }
}
}
int main(){
    using namespace shift;
    load();survey();
    show(8,2,42);show(9,3,7);
    split(10,false);split(10,true);separated();extend(10,8);
    show(10,3,29);
    for(int m:{8,9,10})extend(12,m);
    show(12,4,9);
    extend(14,12);show(14,5,0);
}
