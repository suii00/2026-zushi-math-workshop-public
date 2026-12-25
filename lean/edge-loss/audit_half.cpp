// Independent fixed-point check of an untrusted list of profiles for Half.md.
// Compile this file and run on the text export of the profiles, stdin.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;

static void insist(bool ok){
    if(!ok)throw runtime_error("audit failed");
}
constexpr int words=17,d=34,size2=d*d,neg=-100000;
const string alphabet[words]={"","S","U","SR","UR","SD","UD","URU","SS","URUR","SRU","SU","US","SUR","URD","URR","URS"};
enum {A,B,Y,E,O};
using Matrix=array<int,size2>;
using Row=array<int,d>;
using Kids=vector<int>;
using Seq=array<int,4>;
int id(int i,int j){return d*i+j;}
struct Action{
    Seq w;
    int score;
};
// edge 0 is the upper one, 1,...,k are below the vertex.
// The two lists enumerate incoming jumps into x and the possible
// departing jumps that use the peg at x. No reservations are made yet.
vector<Action> branch[4][2];
vector<Seq> loops[4];
int append(int v,char c){
    for(int i=1;i<words;i++)if(alphabet[i]==alphabet[v]+c)return i;
    return -1;
}
void build(int k,bool loop){
    using Step=vector<pair<int,char>>;
    vector<Step> arrive,depart;
    if(!loop){arrive.push_back({{0,'R'}});depart.push_back({{0,'S'}});}
    for(int i=1;i<=k;i++){
        arrive.push_back({{i,'U'}});depart.push_back({{i,'D'}});
    }
    for(int i=loop;i<=k;i++)for(int j=loop;j<=k;j++)if(i!=j){
        // i -- x -- j
        depart.push_back({{i,i?'S':'D'},{j,j?'R':'U'}});
    }
    set<Seq> active,done;
    active.insert(Seq{});
    while(!active.empty()){
        Seq w=*active.begin();active.erase(active.begin());
        if(!done.insert(w).second)continue;
        // Count how many jumps used x. A jump using x in the middle
        // is counted once through its arriving edge (R or U).
        int n=0;
        for(int i=0;i<=k;i++)for(char c:alphabet[w[i]])
            n+=(i==0?c!='D':c!='S');
        bool peg=(!loop)!=(n&1);
        if(loop){
            if(!peg)loops[k].push_back(w);
        }else if(k==0||w[0]!=0){
            for(int inside=0;inside<=1;inside++){
                int value=peg?(inside?1:-2):0;
                branch[k][inside].push_back({w,value});
                if(peg!=inside){
                    for(int j=0;j<=k;j++){
                        Seq t=w;t[j]+=words;
                        branch[k][inside].push_back({t,value+2*(j!=0)});
                    }
                }
            }
        }
        for(const Step& p:(peg?depart:arrive)){
            Seq t=w;
            for(auto [i,c]:p)t[i]=append(w[i],c);
            if(*min_element(t.begin(),t.end())>=0)active.insert(t);
        }
    }
}
struct Profile{
    int type=0,bits=0;
    Matrix f;
    vector<int> finite;
    vector<int> rank;
    Profile(){f.fill(neg);}
};
vector<Profile> pool;
vector<int> group[5];
int inside(int q,int s){return q==A||(q>=E&&s==0);}
int weight(int q){return inside(q,0)+inside(q,1);}
bool covers(const Profile& stronger,const Profile& weaker){
    if((stronger.bits&weaker.bits)!=weaker.bits)return false;
    for(int p:weaker.finite)if(stronger.f[p]<weaker.f[p])return false;
    return true;
}
bool covered(const Profile& got){
    for(int z:group[got.type])if(covers(got,pool[z]))return true;
    return false;
}
// Use *columns* of the input matrix as templates for a lower
// rectangular bound. Greedily select those covering new coordinates.
struct Piece{Row first,second;int type;};
vector<Piece> pieces;
void rectangles(Profile& p){
    vector<Piece> choices;
    vector<vector<int>> exact;
    for(int j=0;j<d;j++){
        Piece r;r.type=p.type;
        for(int i=0;i<d;i++)r.first[i]=p.f[id(i,j)];
        if(*max_element(r.first.begin(),r.first.end())==neg)continue;
        vector<int> pos;
        for(int k=0;k<d;k++){
            int h=1000;
            for(int i=0;i<d;i++)if(r.first[i]!=neg){
                if(p.f[id(i,k)]==neg){h=neg;break;}
                h=min(h,p.f[id(i,k)]-r.first[i]);
            }
            r.second[k]=h;
            if(h!=neg)for(int i=0;i<d;i++)if(r.first[i]!=neg){
                insist(r.first[i]+h<=p.f[id(i,k)]);
                if(r.first[i]+h==p.f[id(i,k)])pos.push_back(id(i,k));
            }
        }
        choices.push_back(r);exact.push_back(pos);
    }
    Matrix marked{};
    int todo=p.finite.size();
    while(todo){
        int z=-1,most=0;
        for(int j=0;j<int(exact.size());j++){
            int v=0;for(int i:exact[j])v+=!marked[i];
            if(v>most){most=v;z=j;}
        }
        insist(most>0);todo-=most;
        p.rank.push_back(pieces.size());pieces.push_back(choices[z]);
        for(int i:exact[z])marked[i]=1;
    }
}
void read(){
    int n;insist(bool(cin>>n)&&n>0&&n<10000);
    for(int i=0;i<n;i++){
        Profile p;cin>>p.type>>p.bits;
        insist(0<=p.type&&p.type<5&&0<=p.bits&&p.bits<4);
        insist(p.type>=E||p.bits==0);
        for(int j=0;j<size2;j++){
            int x;insist(bool(cin>>x));
            if(x==neg)continue;
            insist(-6<=x&&x<=10);
            p.f[j]=x;p.finite.push_back(j);
        }
        insist(!p.finite.empty());
        rectangles(p);
        group[p.type].push_back(pool.size());pool.push_back(p);
    }
    for(auto& g:group)insist(!g.empty());
}
using Promise=array<int,5>;
Promise demand(int q,int bit){
    if(bit==1)return {1,4,2,5,2};
    if(q==E)return {1,4,5,7,0};
    return {4,8,2,5,0};
}
// Enumerate all unsigned witnesses for a unary transfer of one flag.
bool transfer(int q,int r,int parent_bit,int child_bit){
    auto a=demand(q,parent_bit),b=demand(r,child_bit);
    int lb=b.back();
    for(int s=0;s<=1;s++){
        int gain=neg;
        for(auto x:branch[1][inside(q,s)])if(x.w[0]==a[2*s])
        for(auto y:branch[1][inside(q,s)])if(y.w[0]==a[2*s+1]){
            if(minmax(x.w[1],y.w[1])==minmax(b[2-2*s],b[3-2*s]))
                gain=max(gain,x.score+y.score);
        }
        if(gain==neg)return false;
        lb+=2*gain;
    }
    return lb-2*weight(q)>=a.back();
}
bool paired(const Kids& x){
    if(x.size()!=2)return false;
    for(int i:x)if(pool[i].type!=E||!(pool[i].bits&2))return false;
    return true;
}
void verify_pair(){
    auto t=demand(E,2);insist(t[4]>=0);
    for(int i:{0,1,2,3})insist(find(loops[2].begin(),loops[2].end(),Seq{0,t[i],t[i^1],0})!=loops[2].end());
}
void flags(Profile& out,const Kids& x){
    if(out.type<E)return;
    for(int bit:{1,2}){
        auto [a,b,c,h,t]=demand(out.type,bit);
        if(out.f[id(a,c)]+out.f[id(b,h)]>=t||out.f[id(a,h)]+out.f[id(b,c)]>=t)out.bits|=bit;
        if(x.size()==1){
            const auto& p=pool[x[0]];
            for(int m:{1,2})if((p.bits&m)&&transfer(out.type,p.type,bit,m))out.bits|=bit;
        }
    }
}
map<Kids,int> gains;
// Exact loop test by direct pairs of upper-edge-free actions.
int gain(Kids x){
    sort(x.begin(),x.end());
    if(auto it=gains.find(x);it!=gains.end())return it->second;
    int k=x.size(),g=paired(x)?0:neg;
    insist(1<=k&&k<=3);
    for(auto r:loops[k])for(auto s:loops[k]){
        int z=0;
        for(int j=0;j<k;j++){
            int a=pool[x[j]].f[id(r[j+1],s[j+1])];
            if(a==neg){z=neg;break;}
            z+=a;
        }
        g=max(g,z);
    }
    gains.emplace(x,g);return g;
}
struct Edge{int a,b,v;};
using Tensor=vector<Edge>;
map<Seq,Tensor> partial;
const Tensor& holes(int q,int s,int k,const Seq& z){
    // Leave the last child's index unfilled. Earlier terms are
    // fixed, and the last child will be supplied by the caller.
    Seq key=z;key[k-1]=-1;key[3]=2*q+s;
    auto [it,fresh]=partial.try_emplace(key);
    if(fresh){
        Matrix b;b.fill(neg);
        int at=inside(q,s);
        for(const Action& r:branch[k][at]){
            int opt=2*r.score;bool ok=true;
            for(int i=0;i<k-1;i++){
                auto& term=pieces[z[i]];
                int w=r.w[i+1];
                if(w>=words&&inside(term.type,1-s)==at){ok=false;break;}
                int v=(s?term.first:term.second)[w];
                if(v==neg){ok=false;break;}opt+=v;
            }
            if(ok){
                int u=id(r.w[0],r.w[k]);
                b[u]=max(b[u],opt);
            }
        }
        for(int h=0;h<size2;h++)if(b[h]!=neg)it->second.push_back({h/d,h%d,b[h]});
    }
    return it->second;
}
void combine(Profile& p,const Kids& kids,bool stop){
    int q=p.type,k=kids.size();insist(k<=3);
    if(k==0||(q==O&&paired(kids))){
        for(auto r:branch[0][inside(q,0)])for(auto s:branch[0][inside(q,1)]){
            if(k&&(!(r.w[0]%words)||!(s.w[0]%words)))continue;
            int i=id(r.w[0],s.w[0]);
            p.f[i]=max(p.f[i],2*(r.score+s.score)-weight(q));
        }
        if(!k){flags(p,kids);return;}
    }
    Seq z{-1,-1,-1,-1};
    auto rec=[&](auto&& self,int j)->bool{
        if(j<k){
            for(int t:pool[kids[j]].rank){z[j]=t;if(self(self,j+1))return true;}
            return false;
        }
        Row best[2];
        auto& last=pieces[z[k-1]];
        for(int s:{0,1}){
            best[s].fill(neg);
            const Row& val=s?last.first:last.second;
            bool can=inside(last.type,1-s)!=inside(q,s);
            for(auto e:holes(q,s,k,z))if((can||e.b<words)&&val[e.b]!=neg){
                best[s][e.a]=max(best[s][e.a],e.v+val[e.b]);
            }
        }
        for(int i=0;i<d;i++)if(best[0][i]!=neg)for(int l=0;l<d;l++)if(best[1][l]!=neg){
            int& v=p.f[id(i,l)];
            v=max(v,best[0][i]+best[1][l]-weight(q));
        }
        flags(p,kids);
        return stop&&covered(p);
    };
    rec(rec,0);
}
long long inputs[5][5],triple_count=0;
void check_parent(int q,Kids x){
    inputs[q][x.size()]++;
    Profile p;p.type=q;
    if(x.size()<4)combine(p,x,true);
    else{
        insist(q==Y);
        static map<Kids,Matrix> cache;
        for(int m=14;m>=1;m--){
            Kids a,b;
            for(int j=0;j<4;j++)(m>>j&1?a:b).push_back(x[j]);
            int g=gain(a);if(g==neg)continue;
            if(!cache.count(b)){Profile r;r.type=Y;combine(r,b,false);cache[b]=r.f;}
            auto& h=cache.at(b);
            for(int i=0;i<size2;i++)if(h[i]!=neg)p.f[i]=max(p.f[i],g+h[i]);
            if(covered(p))break;
        }
    }
    if(!covered(p)){
        cerr<<"failed q "<<q<<": ";for(int i:x)cerr<<i<<" ";cerr<<endl;insist(false);
    }
}
// For any three noncompulsory children, check a nonnegative
// loop exists on some nonempty subset, with direct record pairs.
void triples(const Kids& free){
    for(int i:free)if(gain({i})<0)
    for(int j:free)if(i<=j&&gain({j})<0&&gain({i,j})<0)
    for(int h:free)if(j<=h&&gain({h})<0&&gain({i,h})<0&&gain({j,h})<0){
        insist(gain({i,j,h})>=0);
        triple_count++;
    }
}
// Generate nondecreasing multisets; only prune prefixes where
// some one or two children can already be removed, keeping the
// required minimum numbers of each type and at least one child.
void audit(int q,Kids legal){
    int needA=q==B?1:q==Y?2:0;
    int needO=q==E;
    int maxN=max(3,2+needA+needO);
    sort(legal.begin(),legal.end(),[](int i,int j){
        return pair{pool[i].type,i}<pair{pool[j].type,j};
    });
    Kids x;
    auto dfs=[&](auto&& self,int start,int na,int no)->void{
        int k=x.size();
        if(na>=needA&&no==needO){
            auto may=[&](int i){return pool[i].type==A;};
            for(int u=0;u<k;u++)if(pool[x[u]].type!=O){
                if(k>1&&na-may(x[u])>=needA&&gain({x[u]})>=0)return;
                if(k>2)for(int v=0;v<u;v++)if(pool[x[v]].type!=O&&
                    na-may(x[u])-may(x[v])>=needA&&gain({x[u],x[v]})>=0)return;
            }
            check_parent(q,x);
        }
        if(k==maxN)return;
        for(int i=start;i<int(legal.size());i++){
            int z=legal[i],t=pool[z].type;
            if(na<needA&&t!=A)break;
            if(t==O&&no==needO)continue;
            x.push_back(z);self(self,i,na+(t==A),no+(t==O));x.pop_back();
        }
    };
    dfs(dfs,0,0,0);
    cerr<<"type "<<q<<" verified";for(auto v:inputs[q])cerr<<" "<<v;cerr<<endl;
}
Kids collect(initializer_list<int> tags){
    Kids v;
    for(int q:tags)v.insert(v.end(),group[q].begin(),group[q].end());
    return v;
}
int main(){
    read();
    for(int k=0;k<=3;k++){build(k,false);build(k,true);}
    verify_pair();
    int low=10000;
    for(int i:group[B]){
        int best=neg;
        for(int r:{2,6,23})for(int s:{2,6,23}){
            int v=pool[i].f[id(r,s)];
            auto score=[](int a){return a==2?1:a==6?0:2;};
            best=max(best,v+2*(score(r)+score(s))-2);
        }
        insist(best>=0);low=min(low,best);
    }
    triples(group[B]);triples(collect({A,Y,E}));
    cerr<<"triples "<<triple_count<<" root minimum "<<low<<endl;
    audit(A,group[B]);
    audit(O,collect({E,Y}));
    audit(E,collect({E,Y,O}));
    audit(B,collect({A,E,Y}));
    audit(Y,collect({A,E,Y}));
    long long tests=0;
    for(auto& row:inputs)for(auto v:row)tests+=v;
    cout<<"verified "<<pool.size()<<" profiles, "<<tests<<" local inputs"<<endl;
}
