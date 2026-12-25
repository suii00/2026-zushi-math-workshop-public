// Independent fixed-point check of an untrusted list of profiles for OneGap.md.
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
enum {A,B,Y,J,K,L,V,X};
int types;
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
vector<Action> branch[4][2],at_root[4][2];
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
            for(int inside:{0,1}){
                int score=peg?(inside?1:-2):0;
                at_root[k][inside].push_back({w,score});
                if(peg!=inside)for(int j=1;j<=k;j++){
                    Seq t=w;t[j]+=words;
                    at_root[k][inside].push_back({t,score+2});
                }
            }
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
vector<int> group[8];
int inside(int q,int){q%=8;return q==A||q==J||q==V;}
int bonus(int q,int i){return q==X&&i>=words?2:0;}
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
    int n;cin>>types;insist(types==8);insist(bool(cin>>n)&&n>0&&n<10000);
    for(int i=0;i<n;i++){
        Profile p;cin>>p.type>>p.bits;
        insist(0<=p.type&&p.type<types&&0<=p.bits&&p.bits<2);
        insist(p.bits==0||p.type==A||p.type==B||p.type==Y||p.type==J);
        for(int j=0;j<size2;j++){
            int x;insist(bool(cin>>x));
            if(x==neg)continue;
            insist(-10<=x&&x<=10);
            p.f[j]=x;p.finite.push_back(j);
        }
        insist(!p.finite.empty());
        rectangles(p);
        group[p.type].push_back(pool.size());pool.push_back(p);
    }
    for(int i=0;i<types;i++)insist(!group[i].empty());
}
map<Kids,int> gains;
// Exact loop test by direct pairs of upper-edge-free actions.
int gain(Kids x){
    sort(x.begin(),x.end());
    if(auto it=gains.find(x);it!=gains.end())return it->second;
    int k=x.size(),g=neg;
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
        for(const Action& r:(q<8?branch[k][at]:at_root[k][at])){
            int opt=2*r.score+bonus(q,r.w[0]);bool ok=true;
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
    if(k==0){
        for(auto r:branch[0][inside(q,0)])for(auto s:branch[0][inside(q,1)]){

            int i=id(r.w[0],s.w[0]);
            p.f[i]=max(p.f[i],2*(r.score+s.score)-weight(q)+bonus(q,r.w[0])+bonus(q,s.w[0]));
        }
        return;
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
        return stop&&covered(p);
    };
    rec(rec,0);
}

long long inputs[8][5],triple_count=0;
// Rooted square 0-1-2-3-0. Enumerate all local legal plays with
// boundary words, including cycles that are not tree cuts.
void square(){
    set<pair<int,int>> todo,done;
    todo.insert({15,0});
    Row best;best.fill(neg);
    auto adj=[](int i,int j){return (i+j)%2==1;};
    while(!todo.empty()){
        auto [p,w]=*todo.begin();todo.erase(todo.begin());
        if(w<0||!done.insert({p,w}).second)continue;
        int a=(p&1)+((p>>2)&1),c=((p>>1)&1)+((p>>3)&1);
        if(w)for(int h=0;h<=!(p&1);h++){
            int& b=best[w+h*words];
            b=max(b,2*(a-2*c+2*min(c,2-a-h))-2);
        }
        for(int i=0;i<4;i++)if(p>>i&1)
        for(int j=0;j<4;j++)if(adj(i,j)&&(p>>j&1))
        for(int k=0;k<4;k++)if(adj(j,k)&&!(p>>k&1))
            todo.insert({p^(1<<i)^(1<<j)^(1<<k),w});
        todo.insert({p^1,append(w,p&1?'S':'R')});
        if(p&1)for(int i:{1,3})todo.insert({p^1^(1<<i),append(w,p>>i&1?'U':'D')});
    }
    Profile p;p.type=A;p.bits=1;
    for(int i=0;i<d;i++)if(best[i]!=neg)for(int j=0;j<d;j++)if(best[j]!=neg)
        p.f[id(i,j)]=best[i]+best[j];
    insist(covered(p));
}
void check_parent(int q,Kids x){
    inputs[q][x.size()]++;
    Profile p;p.type=q;
    // The opening occurs at this vertex, in one child or, when
    // specified by UR, at the vertex just above that child.
    if(q==A||q==J||q==Y||q==B){
        for(int open=-1;open<int(x.size());open++){
            Kids rest;
            for(int j=0;j<int(x.size());j++)if(j!=open)rest.push_back(x[j]);
            if(rest.size()>3||(!rest.empty()&&gain(rest)<0))continue;
            if(open<0){p.bits|=inside(q,0);continue;}
            auto& c=pool[x[open]];
            if(inside(q,0)==inside(c.type,0))continue;
            if(c.bits||(!inside(q,0)&&c.f[id(4,4)]>=0))p.bits=1;
        }
    }
    if(x.size()<4)combine(p,x,true);
    else{
        insist(q==A||q==K);
        static map<Kids,Matrix> cache[8];
        for(int m=14;m>=1;m--){
            Kids a,b;
            for(int j=0;j<4;j++)(m>>j&1?a:b).push_back(x[j]);
            int g=gain(a);if(g==neg)continue;
            if(!cache[q].count(b)){Profile r;r.type=q;combine(r,b,false);cache[q][b]=r.f;}
            auto& h=cache[q].at(b);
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

Kids collect(initializer_list<int> tags){
    Kids v;
    for(int q:tags)v.insert(v.end(),group[q].begin(),group[q].end());
    return v;
}
template<class F>
void candidates(Kids required,Kids optional,F use){
    // All multisets of at most three optional children, or two
    // when a mandatory one remains. All permitted permutations
    // give the same result since child words are unrestricted.
    set<Kids> seen;
    int k=required.size();
    Kids x;
    auto dfs=[&](auto&& self,int start,int index)->void{
        if(index<k){
            for(int i:group[required[index]]){
                x.push_back(i);self(self,0,index+1);x.pop_back();
            }
            return;
        }
        int n=x.size();
        for(int i=k;i<n;i++){
            if(n>1&&gain({x[i]})>=0)return;
            if(n>2)for(int j=k;j<i;j++)if(gain({x[i],x[j]})>=0)return;
        }
        auto key=x;sort(key.begin(),key.end());
        if(seen.insert(key).second){
            bool omit=false;
            for(int mask=1;mask<(1<<n)-1;mask++){
                Kids a,b;
                for(int j=0;j<n;j++)if(mask>>j&1)a.push_back(x[j]);else b.push_back(pool[x[j]].type);
                bool ok=true;
                for(int tag:required)if(find(b.begin(),b.end(),tag)==b.end())ok=false;
                if(ok&&gain(a)>=0){omit=true;break;}
            }
            if(!omit)use(x);
        }
        if(n>=max(3,2+k))return;
        for(int j=start;j<int(optional.size());j++){
            x.push_back(optional[j]);self(self,j,index);x.pop_back();
        }
    };
    dfs(dfs,0,0);
}
void rule(int q,Kids r,Kids opt){
    candidates(r,opt,[&](const Kids& x){check_parent(q,x);});
}
void induction(){
    read();
    for(int k=0;k<=3;k++){build(k,false);build(k,true);}
    square();
    auto b=group[B],ab=collect({A,B});
    triples(ab);
    rule(A,{},b);
    rule(A,{K,L},b);
    rule(A,{X},b);
    rule(A,{Y},b);
    rule(B,{J},ab);
    rule(Y,{A},ab);
    rule(J,{},b);
    rule(K,{V},b);
    rule(K,{J,B},b);
    rule(L,{},b);
    rule(V,{B},b);
    rule(X,{},b);
    long long total=0;
    for(auto& row:inputs)for(auto v:row)total+=v;
    cout<<"profiles "<<pool.size()<<" triples "<<triple_count<<" inputs "<<total<<endl;
}
// Independently project paths of length two in the graph of the two
// endpoints, the children and one proxy below each child.
struct Visit{
    int a,b,v;
    auto operator<=>(const Visit&)const=default;
};
vector<Visit> visits(bool tri,bool other){
    auto edge=[&](int u,int v){
        if(u>v)swap(u,v);
        if(u==0)return v==1||v==2;
        if(u==1)return (tri&&v==2)||(other&&v==3);
        return (u==2||u==3)&&v==u+2;
    };
    vector<array<int,3>> steps;
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)for(int k=0;k<6;k++){
        if(i==k||!edge(i,j)||!edge(j,k))continue;
        if(j>=2&&(i<2)==(k<2))continue;
        steps.push_back({i,j,k});
    }
    // mask of occupied endpoints, mask ever seen empty, branch words
    set<Seq> done,live{{0,3,0,0},{1,2,0,0},{2,1,0,0}};
    set<Visit> out;
    while(!live.empty()){
        Seq s=*live.begin();live.erase(live.begin());
        if(!done.insert(s).second)continue;
        int m=s[0];
        if(s[1]==3){
            for(int a=-1;a<2;a++)for(int b=-1;b<2;b++){
                if(a>=0&&(!(m>>a&1)||!edge(a,2)))continue;
                if(b>=0&&(!(m>>b&1)||!edge(b,3)||b==a))continue;
                int v=(m&1)+(m>>1)-(a>=0)-(b>=0);
                out.insert({s[2]+words*(a>=0),s[3]+words*(b>=0),-2*v});
            }
        }
        for(auto [i,j,k]:steps){
            if((i<2&&!(m>>i&1))||(j<2&&!(m>>j&1))||(k<2&&(m>>k&1)))continue;
            Seq t=s;
            for(int h:{i,j,k})if(h<2)t[0]^=1<<h;
            t[1]|=t[0]^3;
            if(j>=2)t[j]=append(t[j],i<2?'D':'U');
            else{
                if(i>=2)t[i]=append(t[i],'S');
                if(k>=2)t[k]=append(t[k],'R');
            }
            if(t[2]>=0&&t[3]>=0)live.insert(t);
        }
    }
    return vector<Visit>(out.begin(),out.end());
}
bool physical(int a,int b,bool tri){
    static auto ordinary=visits(false,true),two=visits(true,true),one=visits(true,false);
    const auto& choices=tri?(b<0?one:two):ordinary;
    for(auto x:choices)for(auto y:choices){
        if((x.a>=words||y.a>=words)&&pool[a].type!=A)continue;
        if((x.b>=words||y.b>=words)&&(b<0||pool[b].type!=A))continue;
        int v=2*(x.v+y.v)+pool[a].f[id(x.a,y.a)];
        if(b>=0)v+=pool[b].f[id(x.b,y.b)];
        if(v>=0)return true;
    }
    return false;
}
struct End{
    Matrix full,empty;
    Kids inputs;
    explicit End(Kids q):inputs(q){full.fill(neg);empty.fill(neg);}
    bool stronger(const End& w)const{
        for(int i=0;i<size2;i++)if(full[i]<w.full[i]||empty[i]<w.empty[i])return false;
        return true;
    }
};
// The endpoint starts vacant. The final slot belongs to the other endpoint.
Matrix vacant(const Kids& x){
    int k=x.size();
    Matrix f;f.fill(neg);
    if(k>2)return f;
    vector<Action> possible;
    for(auto a:at_root[k+1][0]){
        if(a.w[k+1]>=words)continue;
        bool ok=true;
        for(int j=0;j<k;j++){
            auto& p=pool[x[j]];int w=a.w[j+1];
            if(w>=words&&!inside(p.type,0)){ok=false;break;}
            bool seen=false;
            for(int l=0;l<d;l++)if(p.f[id(w,l)]!=neg||p.f[id(l,w)]!=neg)seen=true;
            if(!seen){ok=false;break;}
        }
        if(ok)possible.push_back(a);
    }
    for(auto& a:possible)for(auto& b:possible){
        int v=2*(a.score+b.score);
        bool ok=true;
        for(int j=0;j<k;j++){
            int u=pool[x[j]].f[id(a.w[j+1],b.w[j+1])];
            if(u==neg){ok=false;break;}
            v+=u;
        }
        if(ok){
            int& z=f[id(a.w[k+1],b.w[k+1])];z=max(z,v);
        }
    }
    return f;
}
End endpoint(Kids x){
    static map<Kids,pair<Matrix,Matrix>> cache;
    int k=x.size();
    End z(x);
    for(int mask=(1<<k)-1;mask>=0;mask--){
        Kids a,b;
        for(int i=0;i<k;i++)(mask>>i&1?a:b).push_back(x[i]);
        int u=a.empty()?0:gain(a);
        if(u==neg)continue;
        auto [it,fresh]=cache.try_emplace(b);
        if(fresh){
            Profile p;p.type=B;combine(p,b,false);
            for(int i=0;i<d;i++)for(int j:{0,words})p.f[id(i,j)]=p.f[id(j,i)]=neg;
            it->second={p.f,vacant(b)};
        }
        auto& [f,e]=it->second;
        for(int i=0;i<size2;i++){
            if(f[i]!=neg)z.full[i]=max(z.full[i],f[i]+u);
            if(e[i]!=neg)z.empty[i]=max(z.empty[i],e[i]+u);
        }
    }
    return z;
}
bool joins(const End& x,const End& y){
    if(x.empty[0]+y.empty[0]>=0)return true;
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)
        if(x.full[id(i,j)]+y.empty[id(i,j)]>=0||
           x.empty[id(i,j)]+y.full[id(i,j)]>=0)return true;
    return false;
}
bool complete(const End& x,const End& y,bool tri){
    if(joins(x,y))return true;
    auto& a=x.inputs;auto& b=y.inputs;
    if(a.size()==1&&b.size()==1){
        auto& p=pool[a[0]];auto& q=pool[b[0]];
        if(physical(a[0],b[0],false))return true;
        if(p.type==A&&q.type==A){
            int j=id(words+2,words+2);
            if((p.bits&&q.f[j]>=-2)||(q.bits&&p.f[j]>=-2))return true;
        }
    }
    if(!tri||!b.empty())return false;
    if(a.size()==1&&pool[a[0]].bits)return true;
    return a.size()<=2&&physical(a[0],a.size()==2?a[1]:-1,true);
}
vector<Kids> leftovers(const Kids& base){
    vector<Kids> out;
    for(int i:base)if(gain({i})<0){
        out.push_back({i});
        for(int j:base)if(j<=i&&gain({j})<0&&gain({i,j})<0)out.push_back({i,j});
    }
    out.push_back({});
    return out;
}
int cut_profile(Kids x){
    Profile t;t.type=A;
    int n=x.size();
    for(int m=0;m<(1<<n)-1;m++){
        Kids a,b;
        for(int i=0;i<n;i++)(m>>i&1?a:b).push_back(x[i]);
        if(b.size()>3)continue;
        int v=a.empty()?0:gain(a);if(v==neg)continue;
        Profile p;p.type=A;combine(p,b,false);
        for(int i=0;i<size2;i++)if(p.f[i]!=neg)t.f[i]=max(t.f[i],p.f[i]+v);
    }
    for(int i=0;i<size2;i++)if(t.f[i]!=neg)t.finite.push_back(i);
    rectangles(t);pool.push_back(t);
    return pool.size()-1;
}
map<int,Kids> src;
long long retried,exceptional;
void loopback(const End& p,const End& q){
    int i=p.inputs[0],j=q.inputs[0];
    auto& u=src.at(i);auto& v=src.at(j);
    insist(u.size()==1&&v.size()==1);
    int c=u[0],e=v[0];
    if(pool[c].f[0]==neg)swap(c,e);
    insist(pool[c].type==L&&pool[e].type==L);
    insist(pool[c].f[0]!=neg&&pool[e].f[id(2,2)]>=0);
    ++exceptional;
    auto retry=[&](Kids g){
        for(int which:{0,1}){
            auto x=which?u:v;x.insert(x.end(),g.begin(),g.end());
            insist(complete(endpoint({cut_profile(x)}),which?q:p,false));++retried;
        }
    };
    auto& b=group[B];
    for(int a:b){
        if(gain({a})>=0){retry({a});continue;}
        for(int i:b)if(i<=a&&gain({i})<0){
            if(gain({i,a})>=0){retry({i,a});continue;}
            for(int j:b)if(j<=i&&gain({j})<0&&gain({i,j})<0&&gain({a,j})<0){
                insist(gain({a,i,j})>=0);retry({a,i,j});
            }
        }
    }
}
void reduce_family(vector<End>& v,const End& x){
    for(auto& y:v)if(x.stronger(y))return;
    erase_if(v,[&](const End& y){return y.stronger(x);});
    v.push_back(x);
}
int main(){
    induction();
    Kids variants,frontier;
    for(auto x:leftovers(group[B]))for(int k:group[L]){
        auto y=x;y.push_back(k);
        int q=cut_profile(y);src[q]=y;
        variants.push_back(q);
        bool weak=false;
        for(int i:frontier)if(covers(pool[q],pool[i])){weak=true;break;}
        if(weak)continue;
        erase_if(frontier,[&](int i){return covers(pool[i],pool[q]);});
        frontier.push_back(q);
    }
    cout<<"cuts "<<variants.size()<<" minimal "<<frontier.size()<<endl;
    vector<End> base,extra,any,single;
    auto additional=leftovers(collect({A,B}));
    for(auto x:additional)base.push_back(endpoint(x));
    long long triangles=0;
    for(auto list:{group[A],frontier})for(int i:list)for(auto x:additional){
        x.push_back(i);auto order=x;
        rotate(order.begin(),order.end()-1,order.end());
        auto t=endpoint(order);
        if(!src.count(i))for(auto& u:base){
            insist(complete(t,u,true));++triangles;
        }
        reduce_family(any,t);
        if(x.size()>1)reduce_family(extra,t);
    }
    cout<<"triangles "<<triangles<<" all "<<any.size()<<" extra "<<extra.size()<<endl;
    for(auto& x:extra)for(auto& y:any)insist(joins(x,y));
    for(auto list:{group[A],variants})for(int i:list)single.push_back(endpoint({i}));
    long long n=0;
    for(int j=0;j<int(single.size());j++)for(int i=0;i<=j;i++){
        ++n;
        if(!complete(single[i],single[j],false))loopback(single[i],single[j]);
    }
    cout<<"single "<<n<<" exceptions "<<exceptional<<" retries "<<retried<<endl;
}
