// Finite check for OneGap.md.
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

// Each finite entry bounds 2 * (sum of two scores) - total charge.
// A rank-one array is a sum of a row and a column in the max-plus sense.
constexpr int cutoff=10,cap=10;
struct Rank{
    array<array<int,D>,2>a;
    Rank(){for(auto& x:a)x.fill(none);}
};
vector<Rank> R;
struct Table{
    int tag,flag=0;
    array<int,N> cells;
    vector<int> decomp;
    explicit Table(int q):tag(q){cells.fill(none);}
    int gain()const{return cells[0];}
    bool above(const Table&t)const{
        if(flag<t.flag)return false;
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



enum Labels{A,B,Y,J,K,L,V,X,types};
int role(int q,int){return q==A||q==J||q==V?0:1;}
int charge(int q){return role(q,0)?0:2;}
vector<int> P[types];
string name(int q){return string(1,"ABYJKLVX"[q]);}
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
        int z=2*rec.value-(s?0:charge(q));bool ok=true;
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
                int w=mode==Loop?0:2*rec.value-(s==0?charge(q):0);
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
        if(mode==Loop)return u.gain()>=0;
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
    check((q==A||q==K)&&x.size()==4);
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
        int z=mode==Loop?0:2*(x.value+y.value)-charge(a.tag);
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
    if(u.tag!=X)return;
    for(int i=0;i<D;i++)for(int j=0;j<D;j++){
        int& v=u.cells[D*i+j];if(v!=none)v=min(cap,v+2*(i>=W)+2*(j>=W));
    }
}
int split_tables;
// A or J can accept R from an internal opening, with gain at least
// two. B or Y can accept D from an internal opening, with gain at
// least zero. UR denotes starting at the current B or Y instead.
int extension(int q,const vector<int>& x){
    if(q!=A&&q!=J&&q!=B&&q!=Y)return 0;
    bool target=role(q,0)==0;
    if(target&&(x.empty()||(x.size()<=3&&loop(x)>=0)))return 1;
    for(int i=0;i<int(x.size());i++){
        auto& c=T[x[i]];
        if(target==(role(c.tag,0)==0))continue;
        if(!c.flag&&(target||c.cells[4*D+4]<0))continue;
        auto y=x;y.erase(y.begin()+i);
        if(y.empty()||loop(y)>=0)return 1;
    }
    return 0;
}
void add(int q,vector<int> x){
    static set<vector<int>> done;
    auto y=x;y.push_back(-q-1);
    if(!done.insert(y).second)return;
    check(x.size()<=4);++tested[q][x.size()];
    Table z=x.size()==4?split(q,x):go(q,x);
    bonus(z);z.flag=extension(q,x);
    for(int t:P[q])if(z.above(T[t]))return;
    erase_if(P[q],[&](int i){return T[i].above(z);});
    if(x.size()<=3){auto b=direct(q,x);bonus(b);check(b.cells==z.cells);}
    else{
        ++split_tables;auto plain=z;plain.flag=0;check_split(plain,x);
    }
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
    vector<int> loose;vector<pair<int,int>> pairs;
    auto ready=[&](vector<int> x){
        if(extra>=0){
            for(int t:P[extra]){auto y=x;y.insert(y.begin(),t);add(q,y);}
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
        if(bare.cells[j]!=none)bare.cells[j]+=2;
        bare.cells[j]=max({bare.cells[j],u.cells[j],v.cells[j]});
    }
    // Both plays want A. A diagonal bound permits at least one
    // of its two plays to attain at least the mean.
    for(int i=0;i<D;i++)if(bare.cells[i*D+i]!=none)
    for(int j=0;j<D;j++)if(bare.cells[j*D+j]!=none){
        int z=bare.cells[i*D+i]+bare.cells[j*D+j];check(z%2==0);
        bare.cells[i*D+j]=max(bare.cells[i*D+j],z/2);
    }
    bare.flag=1;P[A].push_back(save(bare));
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

using Kids=vector<int>;
struct Virt{
    Table up=Table(B),down=Table(B);
    Kids kids;
    bool flag=false;
    bool above(const Virt& o)const{return up.above(o.up)&&down.above(o.down);}
};
// Projection at the vacant endpoint. Child zero is the other
// endpoint. Its edge cannot be used for a reservation.
Table rootproj(const Kids& x){
    Table a(B);
    if(x.size()>2)return a;
    int k=x.size();
    vector<Record> good;
    for(auto& r:scripts(k+1,Root)[1]){
        if(r.child[0]>=W)continue;
        bool ok=true;
        for(int i=0;i<k;i++){
            auto& t=T[x[i]];int c=r.child[i+1];
            if(c>=W&&role(t.tag,0)){ok=false;break;}
            bool found=false;for(int j=0;j<D;j++)if(t.cells[c*D+j]!=none||t.cells[j*D+c]!=none)found=true;
            if(!found){ok=false;break;}
        }
        if(ok)good.push_back(r);
    }
    for(auto& r:good)for(auto& s:good){
        int z=2*(r.value+s.value);bool ok=true;
        for(int i=0;i<k;i++){
            int h=T[x[i]].cells[r.child[i+1]*D+s.child[i+1]];
            if(h==none){ok=false;break;}
            z+=h;
        }
        if(ok){
            int& c=a.cells[r.child[0]*D+s.child[0]];
            c=max(c,z);
        }
    }
    return a;
}
void plus_table(Table& d,const Table& s,int z){
    if(z==none)return;
    for(int i=0;i<N;i++)if(s.cells[i]!=none)d.cells[i]=max(d.cells[i],s.cells[i]+z);
}
// Keep both orientations of an endpoint. In up the upper edge
// must be used, while in down we start with the endpoint empty.
Virt side(Kids x){
    Virt a;a.kids=x;a.flag=x.size()==1&&T[x[0]].tag==A&&T[x[0]].flag;
    int k=x.size();
    for(int m=0;m<(1<<k);m++){
        Kids p,r;
        for(int j=0;j<k;j++)(m>>j&1?p:r).push_back(x[j]);
        int g=p.empty()?0:loop(p);if(g==none)continue;
        auto b=go(B,r,Branch,true);
        for(int w:{0,W})for(int i=0;i<D;i++)b.cells[w*D+i]=b.cells[i*D+w]=none;
        plus_table(a.up,b,g);
        plus_table(a.down,rootproj(r),g);
    }
    return a;
}
vector<Kids> extras(Kids both){
    vector<Kids> sets={{}};
    for(int i:both)if(loop({i})<0){
        sets.push_back({i});
        for(int j:both)if(i<=j&&loop({j})<0&&loop({i,j})<0)sets.push_back({i,j});
    }
    return sets;
}
// Allow the initial hole at either endpoint or open with a jump
// leaving both endpoints empty. Both must be vacant at some time.
struct Play{
    int l,r,score;
    auto operator<=>(const Play&) const=default;
};
set<Play> makeCore(){
    set<Play> out;
    set<array<int,5>> seen;
    auto rec=[&](auto&& self,int x,int y,int l,int r,int visits)->void{
        if(l<0||r<0)return;
        visits|=(!x)+2*(!y);
        if(!seen.insert({x,y,l,r,visits}).second)return;
        if(visits==3){
            for(int p=0;p<=x;p++)for(int q=0;q<=y;q++)out.insert({l+p*W,r+q*W,-2*(x+y-p-q)});
        }
        auto app=[](int i,char c){return code(words[i]+c);};
        if(!x)self(self,1,y,app(l,'U'),r,visits);
        if(!y)self(self,x,1,l,app(r,'U'),visits);
        if(x){
            self(self,0,y,app(l,'D'),r,visits);
            if(y)self(self,0,0,app(l,'R'),r,visits);
            else self(self,0,1,app(l,'S'),r,visits);
        }
        if(y){
            self(self,x,0,l,app(r,'D'),visits);
            if(x)self(self,0,0,l,app(r,'R'),visits);
            else self(self,1,0,l,app(r,'S'),visits);
        }
    };
    rec(rec,1,0,0,0,0);rec(rec,0,1,0,0,0);rec(rec,0,0,0,0,0);
    return out;
}
int core2(int i,int j){
    static const auto p=makeCore();
    int best=none;
    for(auto& a:p)for(auto& b:p){
        if((role(T[i].tag,0)&&(a.l>=W||b.l>=W))||(role(T[j].tag,0)&&(a.r>=W||b.r>=W)))continue;
        int x=T[i].cells[a.l*D+b.l],y=T[j].cells[a.r*D+b.r];
        if(x==none||y==none)continue;
        int z=x+y+2*(a.score+b.score);
        best=max(best,z);
    }
    return best;
}
// A triangle uses the same first subtree on both endpoints.
// The optional second subtree attaches only to y.
set<Play> triCore(bool extra){
    set<Play> out;
    set<array<int,5>> seen;
    auto rec=[&](auto&& self,int x,int y,int l,int r,int visits)->void{
        if(l<0||r<0)return;
        visits|=(!x)+2*(!y);
        if(!seen.insert({x,y,l,r,visits}).second)return;
        if(visits==3){
            for(int q=0;q<=(extra&&y);q++)for(int p=0;p<=(x+y>q);p++)out.insert({l+p*W,r+q*W,-2*(x+y-p-q)});
        }
        auto app=[](int i,char c){return code(words[i]+c);};
        if(!x)self(self,1,y,app(l,'U'),r,visits);
        if(!y)self(self,x,1,app(l,'U'),r,visits);
        if(x){
            self(self,0,y,app(l,'D'),r,visits);
            if(y)self(self,0,0,app(l,'R'),r,visits);
            else self(self,0,1,app(l,'S'),r,visits);
        }
        if(y){
            self(self,x,0,app(l,'D'),r,visits);
            if(!x)self(self,1,0,app(l,'S'),r,visits);
        }
        if(!extra)return;
        if(!y)self(self,x,1,l,app(r,'U'),visits);
        if(y){
            self(self,x,0,l,app(r,'D'),visits);
            if(x)self(self,0,0,l,app(r,'R'),visits);
            else self(self,1,0,l,app(r,'S'),visits);
            self(self,x,0,app(l,'S'),app(r,'R'),visits);
            self(self,x,0,app(l,'R'),app(r,'S'),visits);
        }
    };
    rec(rec,1,0,0,0,0);rec(rec,0,1,0,0,0);rec(rec,0,0,0,0,0);
    return out;
}
int triangle(int i,int j=-1){
    check(T[i].tag==A&&(j==-1||T[j].tag==A));
    auto p=triCore(j!=-1);
    int best=none;
    for(auto& a:p)for(auto& b:p){
        int x=T[i].cells[a.l*D+b.l],y=j==-1?0:T[j].cells[a.r*D+b.r];
        if(x==none||y==none)continue;
        int z=x+y+2*(a.score+b.score);
        best=max(best,z);
    }
    return best;
}

// The two arrangements with one initial endpoint vacancy and the
// arrangement with both vacated by the first jump.
bool plain(const Virt& a,const Virt& b){
    if(a.down.cells[0]+b.down.cells[0]>=0)return true;
    for(int j=0;j<N;j++)if(a.up.cells[j]+b.down.cells[j]>=0||
                            a.down.cells[j]+b.up.cells[j]>=0)return true;
    return false;
}
long long by_core,by_flag,by_triangle,by_triangle_flag;
bool pair_ok(const Virt& a,const Virt& b){
    if(plain(a,b))return true;
    if(a.kids.size()!=1||b.kids.size()!=1)return false;
    int i=a.kids[0],j=b.kids[0];
    if(core2(i,j)>=0){++by_core;return true;}
    if(T[i].tag!=A||T[j].tag!=A)return false;
    int u=code("U")+W;
    if((a.flag&&T[j].cells[u*D+u]>=-2)||(b.flag&&T[i].cells[u*D+u]>=-2)){
        ++by_flag;return true;
    }
    return false;
}
bool triangle_ok(const Virt& a,const Virt& b){
    if(pair_ok(a,b))return true;
    if(!b.kids.empty())return false;
    if(a.flag){++by_triangle_flag;return true;}
    auto& x=a.kids;
    if((x.size()==1||(x.size()==2&&T[x[1]].tag==A))&&
       triangle(x[0],x.size()==2?x[1]:-1)>=0){
        ++by_triangle;return true;
    }
    return false;
}
template<class Use>
void closed_groups(Use use){
    auto& b=P[B];
    for(int i:b){
        if(loop({i})>=0){use(Kids{i});continue;}
        for(int j:b)if(i<=j&&loop({j})<0){
            if(loop({i,j})>=0){use(Kids{i,j});continue;}
            for(int k:b)if(j<=k&&loop({k})<0&&loop({k,i})<0&&loop({k,j})<0){
                check(loop({i,j,k})>=0);use(Kids{i,j,k});
            }
        }
    }
}
map<int,Kids> original;
long long exceptions,put_back;
void cycle(const Virt& s,const Virt& t){
    int i=s.kids[0],j=t.kids[0];
    check(original.count(i)&&original.count(j));
    check(original.at(i).size()==1&&original.at(j).size()==1);
    int c=original.at(i)[0],d=original.at(j)[0];
    if(T[c].cells[0]==none)swap(c,d);
    int u=code("U");
    check(T[c].cells[0]!=none&&T[d].cells[u*D+u]>=0);
    ++exceptions;
    // A short cycle is addressed by hand. For a longer cycle a
    // nonempty group of B children can be reinserted on one side.
    for(auto k:{i,j})closed_groups([&](Kids g){
        g.insert(g.begin(),original.at(k)[0]);
        auto z=g.size()==4?split(A,g):go(A,g,Branch,true);
        int h=save(z);
        check(pair_ok(side({h}),k==i?t:s));
        ++put_back;
    });
}
void keep(vector<Virt>& out,const Virt& z){
    for(auto& p:out)if(z.above(p))return;
    erase_if(out,[&](const Virt& p){return p.above(z);});
    out.push_back(z);
}
void roots(){
    // P has a matched L child and otherwise only B children.
    // Use all raw inputs for a singleton on each side. Matrix
    // comparisons suffice when one side has additional children.
    Kids raw,rep;
    for(auto& x:extras(P[B]))for(int c:P[L]){
        auto y=x;y.insert(y.begin(),c);
        int i=save(go(A,y,Branch,true));raw.push_back(i);
        original.emplace(i,y);
        bool skip=false;
        for(int j:rep)if(T[i].above(T[j])){skip=true;break;}
        if(skip)continue;
        erase_if(rep,[&](int j){return T[j].above(T[i]);});
        rep.push_back(i);
    }
    cout<<"cut branches "<<raw.size()<<" representatives "<<rep.size()<<endl;

    auto rest=extras(collect({A,B}));
    vector<Virt> loose,both,multi;
    for(auto& x:rest)loose.push_back(side(x));
    long long triangles=0,sets=0;
    auto anchored=[&](int i,bool regular){
        for(auto& x:rest){
            auto y=x;y.insert(y.begin(),i);
            auto h=side(y);++sets;
            if(regular)for(auto& t:loose){
                check(triangle_ok(h,t));++triangles;
            }
            keep(both,h);
            if(!x.empty())keep(multi,h);
        }
    };
    for(int i:P[A])anchored(i,true);
    for(int i:rep)anchored(i,false);
    cout<<"triangle cases "<<triangles<<" sides "<<sets<<" minimal "<<both.size()
        <<" nonsingleton "<<multi.size()<<endl;
    for(auto& s:multi)for(auto& t:both)check(plain(s,t));

    vector<Virt> singles;
    for(int i:P[A])singles.push_back(side({i}));
    for(int i:raw)singles.push_back(side({i}));
    long long pairs=0;
    for(int i=0;i<int(singles.size());i++)for(int j=0;j<=i;j++){
        ++pairs;
        if(!pair_ok(singles[i],singles[j]))cycle(singles[i],singles[j]);
    }
    cout<<"singleton pairs "<<pairs<<" square exceptions "<<exceptions<<" reinsertions "<<put_back<<endl;
    cout<<"core "<<by_core<<" flag "<<by_flag<<" triangle "<<by_triangle
        <<" triangle flag "<<by_triangle_flag<<endl;
}
#ifndef CHECK_ADJACENT_GAPS
int main(){
    induction();
    roots();
}
#endif
