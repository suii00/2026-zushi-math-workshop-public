// Independent fixed-point check of an untrusted list of profiles for TwoNeighbours.md or KonigHalf.md.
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
    int n;cin>>types;insist(types==5||types==8);insist(bool(cin>>n)&&n>0&&n<10000);
    for(int i=0;i<n;i++){
        Profile p;cin>>p.type>>p.bits;
        insist(0<=p.type&&p.type<types&&0<=p.bits&&p.bits<2);
        insist(p.bits==0||(types==5&&(p.type==B||p.type==K)));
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
int new_profile(const Kids& x,int q,bool visit=false){
    Profile t;t.type=q;combine(t,x,false);
    if(visit)for(int i=0;i<d;i++)for(int j=0;j<d;j++)
        if(!(i%words)||!(j%words))t.f[id(i,j)]=neg;
    for(int i=0;i<size2;i++)if(t.f[i]!=neg)t.finite.push_back(i);
    rectangles(t);pool.push_back(t);return pool.size()-1;
}
int leaf,leaf_seen,arm;
int root(int q,const Kids& x){
    insist(!x.empty()&&x.size()<=3);
    Profile r;r.type=q+8;combine(r,x,false);return r.f[0];
}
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
    Profile p;p.type=A;
    for(int i=0;i<d;i++)if(best[i]!=neg)for(int j=0;j<d;j++)if(best[j]!=neg)
        p.f[id(i,j)]=best[i]+best[j];
    insist(covered(p));
}
void check_parent(int q,Kids x){
    inputs[q][x.size()]++;
    Profile p;p.type=q;
    if(types==5){
        if(q==B&&x.size()<=2){
            auto y=x;y.push_back(leaf_seen);
            p.bits=root(B,y)>=0;
        }
        if(q==K&&x.size()==1)p.bits=root(K,{x[0],arm})>=0;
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
int ends(const Profile& p){
    vector<pair<int,int>> vals;
    vals={{2,-2},{19,0},{6,0}};
    int ans=neg;
    for(auto [i,a]:vals)for(auto [j,b]:vals)if(p.f[id(i,j)]!=neg)
        ans=max(ans,p.f[id(i,j)]+2*(a+b));
    return ans;
}
int end_leaf(const Profile& p){
    int ans=neg;
    for(auto [i,a]:vector<pair<int,int>>{{2,-2},{19,1},{6,0}})
    for(auto [j,b]:vector<pair<int,int>>{{2,-2},{19,1},{6,0}})
        if(p.f[id(i,j)]!=neg)ans=max(ans,p.f[id(i,j)]+2*(a+b));
    return ans;
}
int fixed_root(Kids all){
    if(all.size()<=3)return root(A,all);
    int v=neg;
    for(int mask=1;mask<15&&v<0;mask++){
        Kids a,b;
        for(int i=0;i<4;i++)(mask>>i&1?a:b).push_back(all[i]);
        int g=gain(a);if(g==neg)continue;
        int u=root(A,b);
        if(u!=neg)v=max(v,g+u);
    }
    return v;
}
long long roots;
void finish(){
    auto b=group[B];
    if(types==5){
        candidates({},b,[](Kids x){
            if(x.size()!=1)return;
            int v=root(A,x);
            if(x.size()==1&&pool[x[0]].bits)v=max(0,v);
            insist(v>=0);++roots;
        });
        candidates({K},b,[](Kids x){
            int v=neg;
            Profile p;p.type=A;combine(p,x,false);
            v=ends(p);
            if(x.size()==1&&pool[x[0]].bits)v=max(0,v);
            x.push_back(leaf);
            if(v<0)v=fixed_root(x);
            insist(v>=0);++roots;
        });
    }else{
        candidates({},b,[](const Kids& x){
            if(x.empty())return;
            for(int t:group[X]){
                auto a=x;a.push_back(t);
                int v=fixed_root(a);
                if(x.size()==1&&pool[t].f[1]!=neg){
                    Profile p;p.type=A;combine(p,x,false);
                    v=max(v,end_leaf(p));
                }
                insist(v>=0);++roots;
            }
        });
    }
}
int main(){
    read();int n=pool.size();
    for(int k=0;k<=3;k++){build(k,false);build(k,true);}
    leaf=new_profile({},B);
    leaf_seen=new_profile({},A,true);
    arm=new_profile({leaf},A);
    square();
    auto b=group[B],ab=collect({A,B});
    triples(ab);
    rule(A,{},b);
    if(types==5){
        rule(A,{K,Y},b);
        rule(B,{A},ab);
        rule(Y,{},b);
        rule(J,{B},b);
        rule(K,{J},b);
        rule(K,{A,B},b);
    }else{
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
    }
    finish();
    long long total=0;
    for(auto& row:inputs)for(auto v:row)total+=v;
    cout<<"types "<<types<<" profiles "<<n<<" triples "<<triple_count
        <<" inputs "<<total<<" roots "<<roots<<endl;
}
