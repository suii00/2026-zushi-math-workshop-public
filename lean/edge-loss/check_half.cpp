// Finite check for Half.md. C++20 standard library.
// A is wanted in both plays. B and Y are unwanted in both.
// E and O are wanted on alternate sides of a two-coloured tree.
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

enum Mode { Branch, Loop, Hole };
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
constexpr int cutoff=6,cap=10;
struct Rank{
    array<array<int,D>,2>a;
    Rank(){for(auto& x:a)x.fill(none);}
};
vector<Rank> R;
struct Table{
    int tag,flags=0;
    array<int,N> cells;
    vector<int> decomp;
    explicit Table(int q):tag(q){cells.fill(none);}
    int gain()const{return cells[0];}
    bool above(const Table&t)const{
        if((flags&t.flags)!=t.flags)return false;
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



enum Labels{A,B,Y,E,O};
int charge(int q){return q==A?2:(q==E||q==O);}
int role(int q,int i){return q==A?0:(q==E||q==O)?i:1;}
vector<int> P[5];
string name(int q){return string(1,"ABYEO"[q]);}

long long tested[5][5],triples[5],special;
bool paired(const vector<int>& x){
    return x.size()==2&&T[x[0]].tag==E&&T[x[1]].tag==E&&(T[x[0]].flags&T[x[1]].flags&2);
}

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
Table go(int q,const vector<int>& x,Mode mode=Branch){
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
        if(mode!=Branch)return u.gain()>=0;
        if(mode==Branch)for(int t:P[q])if(u.above(T[t]))return true;
        return false;
    };
    run(run,k-1);
    // Insert the two E children at the first vacancy of a one-vertex script.
    if(mode==Branch&&q==O&&paired(x)){
        auto empty=go(O,{});
        for(int i=0;i<D;i++)if(i%W)for(int j=0;j<D;j++)if(j%W){
            int z=i*D+j;
            u.cells[z]=max(u.cells[z],empty.cells[z]);
        }
    }
    // Bits 1 and 2 represent the two simultaneous bounds in Half.md.
    if(mode==Branch&&q>=E){
        auto ok=[&](int a,int b,int c,int d,int t){
            auto g=[&](int i,int j){return u.cells[i*D+j];};
            return max(g(a,c)+g(b,d),g(a,d)+g(b,c))>=t;
        };
        if(ok(1,4,2,5,2))u.flags|=1;
        if(q==E?ok(1,4,5,7,0):ok(4,8,2,5,0))u.flags|=2;
        if(k==1&&T[x[0]].tag>=E){
            int f=T[x[0]].flags;
            if(f&1)u.flags|=q==O?3:1;
            if(q==E&&f&2)u.flags|=2;
        }
    }
    return u;
}
int loop(vector<int> x){
    static map<vector<int>,int> memo;
    sort(x.begin(),x.end(),[](int i,int j){return pair(T[i].tag,i)<pair(T[j].tag,j);});
    if(!memo.count(x)){
        int d=go(A,x,Loop).gain();
        if(paired(x)){d=max(0,d);++special;}
        memo[x]=d;
    }
    return memo.at(x);
}

// With four children, use a nonempty proper subset at the first
// vacancy. Its gain may be negative, and is added to the other part.
Table split(int q,const vector<int>& x){
    check(q==Y&&x.size()==4);
    Table a(q);
    for(int mask=1;mask<15;mask++){
        vector<int> h,t;
        for(int i=0;i<4;i++)(mask>>i&1?h:t).push_back(x[i]);
        int d=loop(h);
        if(d==none)continue;
        static map<vector<int>,Table> cache;
        if(!cache.count(t))cache.emplace(t,go(Y,t,Branch));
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
    if(mode==Branch&&a.tag==O&&paired(kids)){
        for(auto& x:scripts(0,Branch)[0])for(auto& y:scripts(0,Branch)[1]){
            if(!(x.top%W)||!(y.top%W))continue;
            int z=2*(x.value+y.value)-1;
            auto& c=cells[x.top*D+y.top];
            if(z>=-cutoff)c=max(c,min(z,cap));
        }
    }
    if(mode==Loop&&paired(kids))cells[0]=max(0,cells[0]);
    a.cells=cells;
    return a;
}

// May have stopped early when a child subset already dominates a
// representative. The direct calculation must justify every entry.
void check_split(const Table& a,const vector<int>& x){
    Table z(Y);
    for(int mask=1;mask<15;mask++){
        vector<int> h,t;
        for(int i=0;i<4;i++)(mask>>i&1?h:t).push_back(x[i]);
        int d=direct(A,h,Loop).gain();
        if(d==none)continue;
        auto b=direct(Y,t);
        for(int j=0;j<N;j++)if(b.cells[j]!=none&&b.cells[j]+d>=-cutoff)
            z.cells[j]=max(z.cells[j],min(cap,b.cells[j]+d));
    }
    check(z.above(a));
}

int split_tables;
void add(int q,vector<int> x){
    static set<vector<int>> done;
    auto y=x;y.push_back(-q-1);
    if(!done.insert(y).second)return;
    check(x.size()<=4);++tested[q][x.size()];
    Table z=x.size()==4?split(q,x):go(q,x);
    for(int t:P[q])if(z.above(T[t]))return;
    erase_if(P[q],[&](int i){return T[i].above(z);});
    if(x.size()<=3)check(direct(q,x).cells==z.cells);
    else{++split_tables;check_split(z,x);}
    P[q].push_back(save(z));
}
vector<int> collect(initializer_list<int> labels){
    vector<int> v;
    for(int q:labels)v.insert(v.end(),P[q].begin(),P[q].end());
    return v;
}
// The unreserved children are reduced by removing profitable loops.
// A or O must keep at least one child if originally nonempty.
// B or Y must keep one or two A children. E keeps one distinguished O.
void process(int q,vector<int> all,int anchor=-1,int count=0,int odd=-1){
    vector<int> loose;
    vector<pair<int,int>> pairs;
    auto ready=[&](vector<int> x){
        if(odd>=0){
            for(int t:P[odd]){auto y=x;y.insert(y.begin(),t);add(q,y);}
        }else add(q,x);
    };
    if(!count)ready({});
    for(int t:all){
        if(!count&&odd<0)ready({t});
        if(loop({t})<0){
            loose.push_back(t);
            if(!count&&odd>=0)ready({t});
        }
    }
    for(int i=0;i<int(loose.size());i++)for(int j=i;j<int(loose.size());j++){
        int r=loose[i],s=loose[j];
        if(!count&&odd<0)ready({r,s});
        if(loop({r,s})<0){
            pairs.push_back({r,s});
            if(!count&&odd>=0)ready({r,s});
            for(int k=j;k<int(loose.size());k++){
                int t=loose[k];
                if(loop({r,t})<0&&loop({s,t})<0){
                    ++triples[q];check(loop({r,s,t})>=0);
                    if(!count&&odd<0)ready({r,s,t});
                }
            }
        }
    }
    if(!count)return;
    // If there are extra A children, also try removals that
    // change which A children are used as compulsory ones.
    auto passes=[&](const vector<int>& x){
        int k=x.size();
        int total=0;
        for(int i:x)total+=T[i].tag==anchor;
        if(total==count)return true;
        for(int mask=1;mask<(1<<k)-1;mask++){
            int na=total;
            vector<int> z;
            for(int i=0;i<k;i++)if(mask>>i&1){z.push_back(x[i]);na-=T[x[i]].tag==anchor;}
            if(na>=count&&loop(z)>=0)return false;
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
    auto v=P[anchor];
    for(int i:v){
        if(count==1)branch({i});
        else for(int j:v)if(i<=j)branch({i,j});
    }
}
// Verify the local records used by the additional bounds. No reservations.
void verify_words(){
    check(code("S")==1&&code("U")==2&&code("UR")==4&&code("SD")==5);
    check(code("URU")==7&&code("SS")==8);
    auto transition=[](int s,string top,string child,int score){
        auto& v=scripts(1,Branch)[s];
        check(find(v.begin(),v.end(),Record{code(top),score,{code(child)}})!=v.end());
    };
    transition(0,"S","U",1);
    transition(0,"UR","SD",0);
    transition(0,"SS","U",0);
    transition(1,"U","S",0);
    transition(1,"SD","UR",0);
    transition(1,"URU","SS",0);
    for(auto [i,j]:vector<pair<int,int>>{{1,4},{4,1},{5,7},{7,5}}){
        auto& v=scripts(2,Loop)[0];
        check(find(v.begin(),v.end(),Record{0,0,{i,j}})!=v.end());
    }
}

#ifndef PERFECT_ROOTS
int main(){
    verify_words();
    for(int round=1;;round++){
        fill_n(triples,5,0);
        int last=T.size();
        process(A,collect({B}));

        process(O,collect({E,Y}));
        process(E,collect({E,Y}),-1,0,O);
        process(B,collect({A,Y,E}),A,1);
        process(Y,collect({A,Y,E}),A,2);
        if(last<int(T.size()))continue;
        cout<<"rounds "<<round<<" tables "<<T.size()<<" by split "<<split_tables<<endl;
        long long n=0;
        for(int q=0;q<5;q++){
            cout<<name(q)<<" tables "<<P[q].size()<<" triples "<<triples[q]<<" inputs";
            for(long long k:tested[q]){n+=k;cout<<" "<<k;}
            cout<<endl;
        }
        cout<<"inputs "<<n<<" E pairs with the extra guarantee "<<special<<endl;
        break;
    }
    // A leaf in A is the initial hole, with one child in B.
    int low=10000;
    check(!P[B].empty());
    const vector<pair<int,int>> endings={{code("U"),1},{code("UD"),0},{W+code("UD"),2}};
    for(int r:P[B]){
        int val=none;
        for(auto [i,z]:endings)for(auto [j,y]:endings)
            if(T[r].cells[i*D+j]!=none)val=max(val,T[r].cells[i*D+j]+2*(z+y)-2);
        check(val>=0);low=min(low,val);
    }
    cout<<"root cases "<<P[B].size()<<" minimum "<<low<<endl;
}
#endif
