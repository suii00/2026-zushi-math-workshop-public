// Finite check for KonigHalf.md.
// Begin with a fixed independent set I. Reserving a type X vertex
// for its parent allows an exchange and a one-point bonus.
// Child tables are read in reverse play order to reuse the Half.md convention.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

constexpr int W=17, D=2*W, N=D*D, none=-100000;
const array<string,W> words={"","S","U","SR","UR","SD","UD","URU","SS","URUR","SRU","SU","US","SUR","URD","URR","URS"};

void check(bool b){
    if(!b)throw runtime_error("failed finite check");
}

int code(const string& s){
    auto i=find(words.begin(),words.end(),s);
    return i==words.end()?-1:int(i-words.begin());
}

enum Mode { Branch, Loop, Root };
struct State {
    bool hole;
    string top;
    array<string,3> child{};
    auto operator<=>(const State&) const = default;
};
struct Record {
    int top,value;
    array<int,3> child{};
    auto operator<=>(const Record&) const = default;
};

// Project the moves containing x onto all incident edges. In Loop mode there
// is no upper edge. Flags are added only after all incident moves are over.
struct Generator {
    int k;
    Mode mode;
    set<State> seen;
    array<set<Record>,2> out;

    void stop(const State& s){
        // Retain a visit to the first hole for every nonleaf.
        if(mode==Branch && k!=0 && s.top.empty())return;
        // It suffices to permit empty child words in the first two slots.
        for(int i=2;i<k;i++)if(s.child[i].empty())return;
        if(mode==Loop && !s.hole)return;
        for(int side:{0,1}){
            // Type 0 belongs to the target independent set. Type 1 is outside it.
            Record r{code(s.top),s.hole?0:(side?-2:1)};
            for(int i=0;i<k;i++)r.child[i]=code(s.child[i]);
            out[side].insert(r);
            if(mode==Loop || side==int(s.hole))continue;
            if(mode==Branch){
                Record a=r;a.top+=W;out[side].insert(a);
            }
            for(int i=0;i<k;i++){
                Record b=r;b.child[i]+=W;b.value+=2;out[side].insert(b);
            }
        }
    }
    void visit(const State& s){
        if(code(s.top)<0)return;
        for(int i=0;i<k;i++)if(code(s.child[i])<0)return;
        if(!seen.insert(s).second)return;
        stop(s);
        auto next=[&](int i,char u,int j=-2,char v=' '){
            State t=s;t.hole=!t.hole;
            (i<0?t.top:t.child[i])+=u;
            if(j!=-2)(j<0?t.top:t.child[j])+=v;
            visit(t);
        };
        if(s.hole){
            if(mode==Branch)next(-1,'R');      // land at x over parent
            for(int i=0;i<k;i++)next(i,'U');   // land at x over child i
        }else{
            if(mode==Branch)next(-1,'S');
            for(int i=0;i<k;i++){
                next(i,'D');                   // leave x over child i
                if(mode==Branch){
                    next(i,'S',-1,'U');        // child i over x to parent
                    next(i,'R',-1,'D');        // parent over x to child i
                }
                for(int j=0;j<k;j++)if(i!=j)next(i,'S',j,'R');
            }
        }
    }
};

using Scripts=array<vector<Record>,2>;
const Scripts& scripts(int k,Mode mode){
    static map<pair<int,Mode>,Scripts> cache;
    check(0<=k && k<=3);
    auto key=make_pair(k,mode);
    if(!cache.count(key)){
        Generator g{k,mode,{},{}};
        g.visit(State{mode!=Branch,""});
        for(int i:{0,1})cache[key][i].assign(g.out[i].begin(),g.out[i].end());
    }
    return cache.at(key);
}

// Each finite entry bounds scoreScale * (sum of two scores) - total charge.
// A rank-one array is a sum of a row and a column in the max-plus sense.
#ifdef CHECK_THREE_SCORE
#ifdef CHECK_MARGIN
constexpr int scoreScale=3;
int cutoff=9,cap=9;
#else
constexpr int scoreScale=3,cutoff=9,cap=9;
#endif
#else
constexpr int scoreScale=2;
#ifdef CHECK_WEIGHTED_GAP
constexpr int cutoff=6,cap=6;
#else
constexpr int cutoff=6,cap=10;
#endif
#endif
struct Rank{
    array<array<int,D>,2>a;
    Rank(){for(auto& x:a)x.fill(none);}
};
vector<Rank> R;
struct Table{
    int tag;
    array<int,N> cells;
    vector<int> decomp;
    explicit Table(int q):tag(q){cells.fill(none);}
    int gain()const{return cells[0];}
    bool above(const Table&t)const{
        for(int i:{1*D+2,2*D+1,2*D+2,1*D+1,3*D+3,4*D+4,4*D+1,4*D+2,2*D+4,1*D+4,5*D+5,6*D+6,7*D+7}) if(cells[i]<t.cells[i])return false;
        for(int i=0;i<N;i++) if(cells[i]<t.cells[i]) return false;
        return true;
    }
    void add(const Rank&t){
        for(int i=0;i<D;i++)if(t.a[0][i]!=none){
            for(int j=0;j<D;j++)if(t.a[1][j]!=none){
                int z=t.a[0][i]+t.a[1][j];
                cells[i*D+j]=max(cells[i*D+j],z>=-cutoff ? min(z,cap) : none);
            }
        }
    }
    // Decompose the entire joint table. Start with its rows up to shifts.
    // Extend each row to a rectangle dominated by the joint table, then
    // keep enough rectangles for their pointwise maximum to recover it.
    void factor(){
        for(int i=0;i<D;i++){
            if(*max_element(cells.begin()+i*D,cells.begin()+(i+1)*D)==none)continue;
            bool found=false;
            for(int t:decomp){
                int d=none;bool ok=true;
                for(int j=0;j<D;j++){
                    int x=cells[i*D+j],y=R[t].a[1][j];
                    if((x==none)!=(y==none)){ok=false;break;}
                    if(x!=none){
                        if(d==none)d=x-y;
                        else if(d!=x-y){ok=false;break;}
                    }
                }
                if(ok){R[t].a[0][i]=d;found=true;break;}
            }
            if(!found){
                decomp.push_back(R.size());
                Rank r;r.a[0][i]=0;
                copy_n(cells.begin()+i*D,D,r.a[1].begin());R.push_back(r);
            }
        }
        vector<pair<int,int>> scores;
        for(int t:decomp){
            auto &r=R[t];int score=0;
            for(int i=0;i<D;i++){
                int c=100000;
                for(int j=0;j<D;j++)if(r.a[1][j]!=none){
                    int z=cells[i*D+j];
                    if(z==none){c=none;break;}
                    c=min(c,z-r.a[1][j]);
                }
                r.a[0][i]=c;
                if(c!=none)for(int j=0;j<D;j++)if(r.a[1][j]!=none&&c+r.a[1][j]==cells[i*D+j])++score;
            }
            scores.push_back({-score,t});
        }
        sort(scores.begin(),scores.end());decomp.clear();
        array<int,N>covered;covered.fill(none);
        for(auto [s,t]:scores){
            auto &r=R[t];bool improves=false;
            for(int i=0;i<D;i++)if(r.a[0][i]!=none)for(int j=0;j<D;j++)if(r.a[1][j]!=none){
                int v=r.a[0][i]+r.a[1][j];
                check(v<=cells[i*D+j]);
                if(v==cells[i*D+j] && covered[i*D+j]==none){improves=true;covered[i*D+j]=v;}
            }
            if(improves)decomp.push_back(t);
        }
        check(covered==cells);
    }
};
vector<Table>T;
int save(Table t){t.factor();T.push_back(t);return T.size()-1;}



enum Labels{A,B,Y,J,K,L,V,X,
#ifdef CHECK_GAP
    O,
#endif
#ifdef CHECK_WEIGHTED_GAP
    Z,Q,Rt,Ds,
#ifdef CHECK_ALTERNATING
    M,Qm,Ac,Qe,
#elif defined(CHECK_ACTIVE)
    M,Qm,Ym,Jm,Bm,Zm,Xm,Lm,Om,Id,Ar,Br,Zr,Jr,Yr,Lr,Xr,Qr,Or,Le,
#endif
#endif
    types};
int role(int q,int){
#ifdef CHECK_WEIGHTED_GAP
    if(q==Rt)return 0;
#ifdef CHECK_ALTERNATING
    if(q==M||q==Ac)return 0;
#elif defined(CHECK_ACTIVE)
    if(q==M||q==Jm||q==Jr||q==Ar)return 0;
#endif
#endif
    return q==A||q==J||q==V?0:1;
}
int charge(int q){
#ifdef CHECK_THREE_SCORE
    if(q==Rt)return 6;
#ifdef CHECK_ALTERNATING
    if(q==O||q==Q||q==Qm)return -8;
    if(q==Qe)return -9;
#elif defined(CHECK_ACTIVE)
    if(q==Le)return -1;
    if(q==O||q==Q||q==Qm||q==Om||q==Qr||q==Or)return -8;
#else
    if(q==O||q==Q)return -9;
#endif
    return role(q,0)?0:2;
#elif defined(CHECK_WEIGHTED_GAP)
    if(q==Rt)return 4;
    if(q==O||q==Q)return -6;
    return role(q,0)?0:1;
#else
#ifdef CHECK_GAP
    if(q==O)return -10;
#endif
    return role(q,0)?0:2;
#endif
}
vector<int> P[types];
#ifdef CHECK_ACTIVE
string name(int q){
    const string labels[types]={"A","B","Y","J","K","L","V","X","O","Z","Q","T","D",
        "M","Qm","Ym","Jm","Bm","Zm","Xm","Lm","Om","Id",
        "Ar","Br","Zr","Jr","Yr","Lr","Xr","Qr","Or","Le"};
    return labels[q];
}
#else
string name(int q){return string(1,"ABYJKLVXOZQTDMFGE"[q]);}
#endif
long long tested[types][5],triples[types],retained;
int leafA,leafC,arm;
// Cache the maximisation over all children except the first.
// In the child table the two plays occur in the opposite order.
struct Term{int top,first,val;};
const vector<Term>& tail(int q,int s,const vector<int>& r){
    static map<vector<int>,vector<Term>> mem;
    vector<int> key(r);
    key[0]=q*2+s;
    auto [it,fresh]=mem.try_emplace(key);
    if(!fresh)return it->second;
    auto& out=it->second;
    int t=role(q,s),k=r.size()/2;
    array<int,N> best;best.fill(none);
    for(auto& rec:scripts(k,Branch)[t]){
        int z=scoreScale*rec.value-(s?0:charge(q));bool ok=true;
        for(int j=1;j<k;j++){
            int a=rec.child[j],d=R[r[2*j]].a[1-s][a];
            if(d==none||(a>=W&&t==role(r[2*j+1],1-s))){ok=false;break;}
            z+=d;
        }
        if(ok){
            auto& b=best[rec.top*D+rec.child[0]];b=max(b,z);
        }
    }
    for(int i=0;i<N;i++)if(best[i]!=none)out.push_back({i/D,i%D,best[i]});
    return out;
}
// Joint table by rank-one decomposition. A term of the decomposition
// is fixed in each child before maximising separately over the two plays.
Table go(int q,const vector<int>& x,Mode mode=Branch,bool complete=false){
    Table u(q);
    int k=x.size();
    vector<int> r(k),key(2*k);
    auto run=[&](auto&& self,int j)->bool{
        if(j>=0){
            for(int t:T[x[j]].decomp){r[j]=t;key[2*j]=t;key[2*j+1]=j?T[x[j]].tag:-1;if(self(self,j-1))return true;}
            return false;
        }
        Rank z;
        for(int s:{0,1}){
            int t=role(q,s);
            if(k&&mode==Branch){
                for(auto& rec:tail(q,s,key)){
                    int d=R[r[0]].a[1-s][rec.first];
                    if(d==none||(rec.first>=W&&t==role(T[x[0]].tag,1-s)))continue;
                    z.a[s][rec.top]=max(z.a[s][rec.top],d+rec.val);
                }
                continue;
            }
            for(auto& rec:scripts(k,mode)[t]){
                int w=mode==Loop?0:scoreScale*rec.value-(s==0?charge(q):0);
                bool ok=true;
                for(int l=0;l<k;l++){
                    int v=rec.child[l],d=R[r[l]].a[1-s][v];
                    if(d==none||(v>=W&&t==role(T[x[l]].tag,1-s))){ok=false;break;}
                    w+=d;
                }
                if(ok)z.a[s][rec.top]=max(z.a[s][rec.top],w);
            }
        }
        u.add(z);
#ifdef CHECK_MARGIN
        if(mode==Loop)return complete ? u.gain()>0 : u.gain()>=0;
#else
        if(mode==Loop)return u.gain()>=0;
#endif
        if(!complete&&mode==Branch)for(int t:P[q])if(u.above(T[t]))return true;
        return false;
    };
    run(run,k-1);
    return u;
}
int loop(vector<int> x){
    static map<vector<int>,int> memo;
    sort(x.begin(),x.end(),[](int i,int j){return pair(T[i].tag,i)<pair(T[j].tag,j);});
    if(!memo.count(x)){
        int d=go(A,x,Loop).gain();
        memo[x]=d;
    }
    return memo.at(x);
}

// With four children, use a nonempty proper subset at the first
// vacancy. Its gain may be negative, and is added to the other part.
Table split(int q,const vector<int>& x){
#ifdef CHECK_ALTERNATING
    check((q==M||q==Ds)&&x.size()==4);
#elif defined(CHECK_ACTIVE)
    check((q==A||q==M||q==Ar||q==Z||q==Zr||q==V||q==Ds)&&x.size()==4);
#elif defined(CHECK_WEIGHTED_GAP)
    check((q==A||q==K||q==Ds)&&x.size()==4);
#else
    check((q==A||q==K)&&x.size()==4);
#endif
    Table a(q);
    for(int mask=1;mask<15;mask++){
        vector<int> h,t;
        for(int i=0;i<4;i++)(mask>>i&1?h:t).push_back(x[i]);
        int d=loop(h);
        if(d==none)continue;
        static map<vector<int>,Table> store[types];auto& cache=store[q];
        if(!cache.count(t))cache.emplace(t,go(q,t,Branch));
        auto& v=cache.at(t);
        for(int j=0;j<N;j++)if(v.cells[j]!=none&&v.cells[j]+d>=-cutoff)a.cells[j]=max(a.cells[j],min(cap,v.cells[j]+d));
        for(int t:P[q])if(a.above(T[t]))return a;
    }
    return a;
}
// Independently recompute the full table for one to three children and leaves
// whenever we retain a new representative. Iterate over pairs of local records directly.
Table direct(int q,const vector<int>& kids,Mode mode=Branch){
    Table a(q);
    int k=int(kids.size());
    array<vector<Record>,2> lists;
    for(int s:{0,1})for(auto& rec:scripts(k,mode)[role(a.tag,s)]){
        bool possible=true;
        for(int i=0;i<k;i++){
            auto& t=T[kids[i]];
            int v=rec.child[i];
            if(v>=W && role(t.tag,1-s)==role(a.tag,s)){possible=false;break;}
            bool found=false;
            for(int j=0;j<D;j++)if(t.cells[s?v*D+j:j*D+v]!=none){
                found=true;break;
            }
            if(!found){possible=false;break;}
        }
        if(possible)lists[s].push_back(rec);
    }
    array<int,N> cells;cells.fill(none);
    for(auto& x:lists[0])for(auto& y:lists[1]){
        int z=mode==Loop?0:scoreScale*(x.value+y.value)-charge(a.tag);
        bool ok=true;
        for(int i=0;i<k;i++){
            int d=T[kids[i]].cells[y.child[i]*D+x.child[i]];
            if(d==none){ok=false;break;}
            z+=d;
        }
        if(ok&&z>=-cutoff){
            auto& c=cells[x.top*D+y.top];
            c=max(c,min(z,cap));
        }
    }
    a.cells=cells;
    return a;
}

// May have stopped early when a child subset already dominates a
// representative. The direct calculation must justify every entry.
void check_split(const Table& a,const vector<int>& x){
    Table z(a.tag);
    for(int mask=1;mask<15;mask++){
        vector<int> h,t;
        for(int i=0;i<4;i++)(mask>>i&1?h:t).push_back(x[i]);
        int d=direct(A,h,Loop).gain();
        if(d==none)continue;
        auto b=direct(a.tag,t);
        for(int j=0;j<N;j++)if(b.cells[j]!=none&&b.cells[j]+d>=-cutoff)
            z.cells[j]=max(z.cells[j],min(cap,b.cells[j]+d));
    }
    check(z.above(a));
}


// If an X is reserved for its parent, exchanging it with the
// parent gives one extra point beyond the ordinary pair.
void bonus(Table& u){
#ifdef CHECK_ACTIVE
    if(u.tag!=X&&u.tag!=Xm&&u.tag!=Xr)return;
#else
    if(u.tag!=X)return;
#endif
    for(int i=0;i<D;i++)for(int j=0;j<D;j++){
        int& v=u.cells[D*i+j];if(v!=none)v=min(cap,v+scoreScale*(i>=W)+scoreScale*(j>=W));
    }
}
int split_tables;
void add(int q,vector<int> x){
#ifndef CHECK_THREE_SCORE
    static set<vector<int>> done;
    auto y=x;y.push_back(-q-1);
    if(!done.insert(y).second)return;
#endif
    check(x.size()<=4);++tested[q][x.size()];
    Table z=x.size()==4?split(q,x):go(q,x);
    bonus(z);
    for(int t:P[q])if(z.above(T[t]))return;
    erase_if(P[q],[&](int i){return T[i].above(z);});
    if(x.size()<=3){auto b=direct(q,x);bonus(b);check(b.cells==z.cells);}
    else{++split_tables;check_split(z,x);}
    ++retained;P[q].push_back(save(z));
}
vector<int> collect(initializer_list<int> labels){
    vector<int> v;
    for(int q:labels)v.insert(v.end(),P[q].begin(),P[q].end());
    return v;
}
// In a rule without compulsory children, a nonleaf keeps at least one child.
// There may also be a required child and a distinguished second child.
// The anchor is permanent, unless another child can play the same role.
void process(int q,vector<int> all,int anchor=-1,int extra=-1){
#ifdef CHECK_THREE_SCORE
    // Each signature has one fixed family of optional children.
    // Old products were already covered, even if some representatives
    // have since been replaced by weaker ones.
    static map<array<int,3>,int> bound;
    auto& mark=bound[{q,anchor,extra}];
    int lo=mark;
    mark=int(T.size());
#else
    constexpr int lo=0;
#endif
    vector<int> loose;vector<pair<int,int>> pairs;
    auto ready=[&](vector<int> x){
        bool fresh=!lo||any_of(x.begin(),x.end(),[&](int j){return j>=lo;});
        if(!fresh&&extra<0)return;
        if(extra>=0){
            for(int t:P[extra])if(fresh||t>=lo){auto y=x;y.insert(y.begin(),t);add(q,y);}
        }else add(q,x);
    };
    if(anchor<0)ready({});
    for(int t:all){
        if(anchor<0)ready({t});
        if(loop({t})<0)loose.push_back(t);
    }
    for(int i=0;i<int(loose.size());i++)for(int j=i;j<int(loose.size());j++){
        int r=loose[i],s=loose[j];
        if(anchor<0)ready({r,s});
        if(loop({r,s})<0){
            pairs.push_back({r,s});
            for(int k=j;k<int(loose.size());k++){
                int t=loose[k];
                if(loop({r,t})<0&&loop({s,t})<0){
                    ++triples[q];check(loop({r,s,t})>=0);
                    if(anchor<0)ready({r,s,t});
                }
            }
        }
    }
    if(anchor<0)return;
    // Check for further removals that change the compulsory child.
    auto passes=[&](const vector<int>& x){
        int k=x.size();
        int total=0;
        for(int i:x)total+=T[i].tag==anchor;
        if(total==1)return true;
        for(int mask=1;mask<(1<<k)-1;mask++){
            int na=total;
            vector<int> z;
            for(int i=0;i<k;i++)if(mask>>i&1){z.push_back(x[i]);na-=T[x[i]].tag==anchor;}
            if(na>=1&&loop(z)>=0)return false;
        }
        return true;
    };
    auto branch=[&](vector<int> x){
        ready(x);
        int last=x.back();
        for(int i:loose)if(T[i].tag!=anchor||i>=last){
            auto y=x;y.push_back(i);
            if(passes(y))ready(y);
        }
        for(auto [i,j]:pairs)if((T[i].tag!=anchor||i>=last)&&(T[j].tag!=anchor||j>=last)){
            auto y=x;y.push_back(i);y.push_back(j);
            if(passes(y))ready(y);
        }
    };
    for(int i:P[anchor])branch({i});
}

// Four-cycle h,x,y,z,h with root h in A. Compare two ordinary
// tree cuts and inserting the loop y,x,h followed by h,z,y.
void square(){
    leafA=save(go(A,{}));leafC=save(go(B,{}));
    Table bare=go(A,{});
    for(int i=0;i<D;i++)for(int j=0;j<D;j++)
        if(!(i%W)||!(j%W))bare.cells[D*i+j]=none;
    arm=save(go(A,{leafC}));
    Table u=go(A,{leafC,save(go(B,{leafA}))});
    Table v=go(A,{save(go(B,{arm}))});
    for(int j=0;j<N;j++){
        if(bare.cells[j]!=none)bare.cells[j]+=2*scoreScale-charge(A);
        bare.cells[j]=max({bare.cells[j],u.cells[j],v.cells[j]});
    }
    // Both plays want A. A diagonal bound permits at least one
    // of its two plays to attain at least the mean.
    for(int i=0;i<D;i++)if(bare.cells[i*D+i]!=none)
    for(int j=0;j<D;j++)if(bare.cells[j*D+j]!=none){
        int z=bare.cells[i*D+i]+bare.cells[j*D+j];
#ifdef CHECK_WEIGHTED_GAP
        if(z%2)--z; // round the mean down
#else
        check(z%2==0);
#endif
        bare.cells[i*D+j]=max(bare.cells[i*D+j],z/2);
    }
    P[A].push_back(save(bare));
}
// The root h has one distinguished X child and at least one B.
// At most three B children remain. When just one B remains and X
// is a leaf, we may choose X itself as the initial hole.
void roots(){
    long long cases[3]{},alternative=0;
    int low[3]={1000,1000,1000};
    for(int x:P[X]){
        auto test=[&](vector<int> y){
            int k=y.size();check(1<=k&&k<=3);
            bool leaf=T[x].cells[code("S")]!=none;
            vector<int> all=y;all.insert(all.begin(),x);
            int g=none;
            if(k<=2)g=go(A,all,Root).gain();
            else{
                for(int mask=1;mask<15&&g<0;mask++){
                    vector<int> a,b;
                    for(int i=0;i<4;i++)(mask>>i&1?a:b).push_back(all[i]);
                    int v=loop(a);if(v==none)continue;
                    int u=go(A,b,Root).gain();if(u!=none)g=max(g,v+u);
                }
            }
            if(g<0&&k==1&&leaf){
                ++alternative;
                Table u=go(A,y,Branch,true);
                const vector<pair<int,int>> ends={{code("U"),-2},
                    {W+code("U"),1},{code("UD"),0}};
                for(auto [i,v]:ends)for(auto [j,w]:ends){
                    int z=u.cells[D*i+j];
                    if(z!=none)g=max(g,z+2*(v+w));
                }
            }
            check(g>=0);
            ++cases[k-1];low[k-1]=min(low[k-1],g);
        };
        for(int i:P[B]){
            test({i});if(loop({i})>=0)continue;
            for(int j:P[B])if(i<=j&&loop({j})<0){
                test({i,j});if(loop({i,j})>=0)continue;
                for(int k:P[B])if(j<=k&&loop({k})<0&&loop({k,i})<0&&loop({k,j})<0)
                    test({i,j,k});
            }
        }
    }
    for(int j:{0,1,2}){
        check(cases[j]>0);
        cout<<j+1<<" root neighbours besides X: "<<cases[j]<<" low "<<low[j]<<endl;
    }
    cout<<"alternative root "<<alternative<<endl;
}
void induction(){
    square();
    for(int round=1;;round++){
        size_t last=T.size();
        fill_n(triples,types,0);
        process(J,collect({B}));
        process(A,collect({B}));
        process(V,collect({B}),B);
        process(L,collect({B}));
        process(K,collect({B}),V);
        process(K,collect({B}),B,J);
        process(A,collect({B}),K,L);
        process(X,collect({B}));
        process(A,collect({B}),X);
        process(A,collect({B}),Y);
        process(Y,collect({A,B}),A);
        process(B,collect({A,B}),J);
#ifdef CHECK_GAP
        process(O,collect({A,B}));
        process(B,collect({A,B}),O);
#endif
        if(T.size()!=last)continue;
        cout<<"rounds "<<round<<" adopted "<<retained<<" by split "<<split_tables<<endl;
        long long n=0;
        for(int q=0;q<types;q++){
            cout<<name(q)<<" tables "<<P[q].size()<<" triples "<<triples[q]<<" inputs";
            for(long long v:tested[q]){n+=v;cout<<" "<<v;}
            cout<<endl;
        }
        cout<<"inputs "<<n<<endl;
        break;
    }
}

#ifndef CHECK_GAP
int main(){
    induction();
    roots();
}
#endif
