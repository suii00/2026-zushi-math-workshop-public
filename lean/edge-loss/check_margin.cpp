// Uniform improvement of ForkThird.md. See Margin.md.
#define CHECK_FORK
#define CHECK_MARGIN
#include "check_active.cpp"

#if defined(MARGIN_RECHECK) && defined(MARGIN_CHECK_SKIPS)
#error "Choose either a full replay or a check of each proposed skip"
#endif

#ifdef MARGIN_RECHECK
constexpr bool reuseContexts=false;
#else
constexpr bool reuseContexts=true;
#endif

using Grid=array<Kids,types>;
constexpr int limit=64, width=12;
Grid freeSet,returnSet;
vector<Kids> support;
long long products,verified;
struct Mark { int atom=0,mass=0,run=0; };
vector<Mark> marks;

// A baseline table of the same type can be raised by one.
bool pays(const Table& z){
    static int hot[types];
    auto test=[&](int i){
        for(int j:support[i])if(z.cells[j]<=T[i].cells[j])return false;
        return true;
    };
    int& p=hot[z.tag];
    if(p&&test(p-1))return true;
    for(int i:P[z.tag])if(test(i)){p=i+1;return true;}
    return false;
}
int chain(int q,int s){
    if(q==X||q==Xm||q==Xr)return 1;
    if((q==A||q==M||q==Ar)&&s==1)return 2;
    if((q==Q||q==Qm||q==Qr)&&s==2)return 3;
    if((q==B||q==Br||q==Id)&&s==3)return 4;
    return 0;
}

// The sequence special edge, target, unique-neighbour cover vertex
// is a complete graph in the case where chain() triggers a restart.
void chamber(){
    auto node=[](int q,Kids x){
        Table u=go(q,x,Branch,true),v=direct(q,x);
        bonus(u);bonus(v);check(u.cells==v.cells);
        return save(u);
    };
    for(int q:{B,Bm,Br})for(int p:{B,Bm,Br})if(q==B||p!=B){
        int total=0;
        for(int y:P[p]){
            auto a=T[node(B,{node(Q,{node(A,{node(X,{y})})})})];
            auto b=T[node(B,{node(A,{node(Q,{node(L,{y})})})})];
            auto c=T[node(B,{node(L,{y}),node(Q,{node(A,{})})})];
            for(int i=0;i<N;i++)a.cells[i]=max({a.cells[i],b.cells[i],c.cells[i]});
            a.tag=q;check(pays(a));++total;
        }
        cout<<"complete "<<name(q)<<" from "<<name(p)<<" cases "<<total<<endl;
    }
}

// Allow all cyclic choices of the last child, where the empty word
// is disallowed for three children. Stop as soon as the gain is positive.
int closeGroup(Kids x,bool slow=false){
    static map<Kids,int> memo;
    sort(x.begin(),x.end());
    if(!slow){
        auto i=memo.find(x);
        if(i!=memo.end())return i->second;
    }
    int score=none;
    for(int k=0;k<(x.size()==3?3:1);k++){
        score=max(score,(slow?direct(A,x,Loop):go(A,x,Loop,true)).gain());
        if(x.size()==3)rotate(x.begin(),x.begin()+1,x.end());
    }
    if(!slow)memo[x]=score;
    return score;
}

// A split may use a negative group at the first vacancy. For each
// retained product also compare with a direct enumeration of record pairs.
Table product(int q,const Kids& x,bool slow=false){
    int n=x.size();
    check(n<=5);
    Table z(q);
    if(n<=3)z=slow?direct(q,x):go(q,x,Branch,true);
    else{
        for(int m=1;m<(1<<n)-1;m++){
            Kids a,b;
            for(int i=0;i<n;i++)((m>>i)&1?a:b).push_back(x[i]);
            if(a.size()>3||b.size()>3)continue;
            int d=closeGroup(a,slow);
            if(d==none)continue;
            auto extend=[&](const Table& v){
                for(int h=0;h<N;h++)if(v.cells[h]!=none&&v.cells[h]+d>=-cutoff)
                    z.cells[h]=max(z.cells[h],min(cap,v.cells[h]+d));
            };
            if(slow)extend(direct(q,b));
            else{
                struct Cached {Kids key;Table val=Table(0);};
                static Cached cache[4096];
                int idx=q;
                for(int i:b)idx=(idx*251+i)&4095;
                auto& hit=cache[idx];
                Kids k=b;
                k.push_back(-q-1);
                if(hit.key!=k){hit.key=std::move(k);hit.val=go(q,b,Branch,true);}
                extend(hit.val);
                if(d>=0&&pays(z))break;
            }
        }
    }
    bonus(z);
    return z;
}

int adopt(const Table& z,const Kids& x,bool alias){
    if(!alias){
        check(product(z.tag,x,true).above(z));
        ++verified;
    }
    return save(z);
}
void addFree(Table& z,const Kids& x,Mark u,bool alias=false){
    if(pays(z))return;
    auto& y=freeSet[z.tag];
    auto same=[&](int i){return marks[i].atom==u.atom&&marks[i].run==u.run;};
    for(int i:y)if(same(i)&&marks[i].mass>=u.mass&&z.above(T[i]))return;
    erase_if(y,[&](int i){return same(i)&&marks[i].mass<=u.mass&&T[i].above(z);});
    check(u.mass<=width);
    int j=adopt(z,x,alias);
    y.push_back(j);
    marks.resize(T.size());
    marks[j]=u;
}

void fresh(int q,const Kids& x,int atom=0){
    ++products;
    Mark u;
    u.atom=(q==Rt&&x.empty())?1:atom;
    u.mass=(!role(q,0)&&q!=Rt);
    for(int i:x)u.mass+=marks[i].mass;
    if(x.size()==1){
        int t=marks[x[0]].run;
        u.run=chain(q,t);
        if(t==4&&u.run==1)return;
    }
    auto z=product(q,x);
    addFree(z,x,u);
}

// Among optional children, first remove positive groups and bare
// unmatched leaves. A surviving triple consists of bare special pairs.
// Keep three when needed to avoid labelling a non-unary step unary.
vector<Kids> sides(const Kids& all,bool keepThree){
    vector<Kids> out{{}};
    Kids loose;
    for(int i:all){
        if(marks[i].atom==1)check(closeGroup({i})>=0);
        if(closeGroup({i})<=0){
            out.push_back({i});
            if(marks[i].atom!=1)loose.push_back(i);
        }
    }
    for(int i:loose)for(int j:loose)if(i<=j&&closeGroup({i,j})<=0){
        out.push_back({i,j});
        for(int k:loose)if(j<=k&&closeGroup({i,k})<=0&&closeGroup({j,k})<=0
                           &&closeGroup({i,j,k})<=0){
            check(marks[i].atom==2&&marks[j].atom==2&&marks[k].atom==2);
            check(closeGroup({i,j,k})==0);
            if(keepThree)out.push_back({i,j,k});
        }
    }
    return out;
}
struct Rule{
    int q,a,b;
    Kids optional;
    vector<Kids> options;
};
vector<Rule> rules;
vector<pair<int,int>> aliases;
Kids take(const Kids& tags){
    Kids v;
    for(int p:tags)v.insert(v.end(),freeSet[p].begin(),freeSet[p].end());
    return v;
}
bool protect(int a){return a==X||a==Xm||a==Xr;}
void applyRule(int q,Kids tags,int a=-1,int b=-1){
    static map<array<int,3>,int> before;
    int& seen=before[{q,a,b}];
    int lo=seen;
    seen=T.size();
    auto all=take(tags);
    auto opts=sides(all,protect(a));
    for(const auto& x:opts){
        int w=0;
        for(int i:x)w+=marks[i].mass;
        check(w<=11);
    }
    rules.push_back({q,a,b,tags,{}});
    auto run=[&](Kids x){
        for(auto y:opts){
            y.insert(y.begin(),x.begin(),x.end());
            if(!lo||any_of(y.begin(),y.end(),[&](int i){return i>=lo;}))fresh(q,y);
        }
    };
    if(a<0){
        if(!lo)fresh(q,{});
        for(int i:all)run({i});
    }else if(b>=0){
        for(int i:freeSet[a])for(int j:freeSet[b])if(a!=b||i<=j)run({i,j});
    }else for(int i:freeSet[a])run({i});
}
void aliasFree(int q,Kids tags){
    for(int p:tags){
        check(role(q,0)==role(p,0));
        aliases.emplace_back(q,p);
        for(int i:freeSet[p]){
            Table z=T[i];z.tag=q;z.decomp.clear();
            addFree(z,{i},marks[i],true);
        }
    }
}

#ifdef MARGIN_CHARGES
#include "charge_sides.hpp"
#endif

// Same productions as the final stage of check_active.cpp.
void buildFree(){
    for(int round=1;;round++){
        aliases.clear();rules.clear();
        size_t was=T.size();
        applyRule(J,{Z});
        applyRule(Jm,{Zm});
        applyRule(Jr,{Zr});
        applyRule(Rt,{Ds});
        aliasFree(A,{Rt,Ar});
        aliasFree(Ar,{M});
        applyRule(L,{B});
        applyRule(Lm,{Bm});
        applyRule(Lr,{Br});
        applyRule(M,{Z},Zr,Lm);
        applyRule(V,{Z},Z,Z);
        applyRule(V,{},K);
        applyRule(K,{B},V);
        applyRule(M,{Z},K,Lm);
        applyRule(Ar,{Z},Z,Lm);
        applyRule(Ar,{Zr},Zr,Lr);
        applyRule(A,{Zm},Zm,L);
        applyRule(X,{B});
        applyRule(Xm,{Bm});
        applyRule(Xr,{Br});
        applyRule(M,{Z},Xm);
        applyRule(Ar,{Zr},Xr);
        applyRule(A,{Zm},X);
        applyRule(Y,{A,B},A);
        applyRule(Ym,{M,Bm},M);
        applyRule(Yr,{Ar,Br},Ar);
        applyRule(M,{Z},Ym);
        applyRule(Ar,{Zr},Yr);
        applyRule(A,{Zm},Y);
        applyRule(Bm,{A,B},Jm);
        applyRule(Br,{Ar,Br},Jr);
        applyRule(B,{M,Bm},J);
        applyRule(O,{B});
        applyRule(Om,{Bm});
        applyRule(Or,{Br});
        applyRule(Q,{A,B},A);
        applyRule(B,{M,Bm},Q);
        if(round==1){
            int bare=save(product(Om,{}));
            marks.resize(T.size());
            fresh(Ds,{bare},2);
        }
        applyRule(Ds,{B},B,Om);
        applyRule(Z,{Bm},Bm,O);
        applyRule(Zr,{Br},Br,Or);
        applyRule(Qm,{M,Bm},M);
        applyRule(Id,{A,B},Qm);
        applyRule(Qr,{Ar,Br},Ar);
        applyRule(Br,{Ar,Br},Qr);
        aliasFree(Ds,{Id});
        aliasFree(Bm,{Id});
        aliasFree(Br,{Bm});
        aliasFree(B,{Br});
        aliasFree(Zm,{Bm,Ds});
        aliasFree(Zr,{Br,Ds});
        aliasFree(Z,{B,Zr});
        if(was==T.size()){
            size_t total=0;
            int high=0;
            for(auto& v:freeSet)for(int i:v){++total;high=max(high,marks[i].mass);}
            cout<<"free rounds "<<round<<" inputs "<<products<<" states "<<total
                <<" maximum mass "<<high<<endl;
            break;
        }
    }
#ifdef MARGIN_CHARGES
    original=freeSet;
#endif
    // In the other closure, all free side branches may be charged width.
    for(int q=0;q<types;q++){
        Kids old;
        auto& kept=freeSet[q];
        swap(old,kept);
        for(int i:old){
            if(!marks[i].atom&&!marks[i].run)returnSet[q].push_back(i);
            auto same=[&](int j){return marks[i].atom==marks[j].atom;};
            if(any_of(kept.begin(),kept.end(),[&](int j){return same(j)&&T[i].above(T[j]);}))continue;
            erase_if(kept,[&](int j){return same(j)&&T[j].above(T[i]);});
            kept.push_back(i);
        }
    }
    for(auto& r:rules)
        r.options=sides(take(r.optional),protect(r.a)||r.q==J);
}

// A B vertex immediately below a special Q has a target child J.
// Four consecutive ordinary pairs and one special pair with an
// unmatched leaf are tested below. a=1 denotes a unique target
// neighbour, a=2,3,4 gives the second target neighbour on the chain.
int piece(int a,int y,int leaf){
    auto node=[](int q,Kids x,bool exchange=false){
        Table z=go(q,x,Branch,true);
        check(z.cells==direct(q,x).cells);
        if(exchange){
            check(q==J);
            // Here the child is the target. Reserving it in a play
            // permits the exchange with the parent, worth exactly 3.
            for(int i=0;i<D;i++)for(int j=0;j<D;j++){
                int& v=z.cells[i*D+j];
                if(v!=none)v=min(cap,v+3*(i>=W)+3*(j>=W));
            }
        }
        return save(z);
    };
    int base=node(B,{node(Q,{leaf,y})});
    int u=base;
    for(int i=4;i>0;i--)u=node(B,{node(J,{u},a==1&&i==1)});
    if(a==1)return u;
    Table out=T[u];
    out.decomp.clear();
    int tail=base;
    for(int i=4;i>a;i--)tail=node(B,{node(J,{tail})});
    for(int k=0;k<=2*a-2;k++){
        // Positions 0,1,...,2a-1 along the cycle, even outside I.
        // Add the closing edge and remove the edge k,k+1.
        Kids left,right;
        for(int i=k;i>=1;i--)left={node((i%2)?J:B,left)};
        for(int i=k+1;i<=2*a-2;i++)right={node((i%2)?J:B,right)};
        right.insert(right.begin(),tail);
        left.push_back(node(J,right));
        int j=node(B,left);
        for(int i=0;i<N;i++)out.cells[i]=max(out.cells[i],T[j].cells[i]);
    }
    return save(out);
}
void twoPieces(){
    int leaf=save(product(Rt,{}));
    check(T[leaf].cells==direct(Rt,{}).cells);
    for(int a=1;a<=4;a++){
        int left=0;
        for(int y:P[B]){
            int u=piece(a,y,leaf);
            if(pays(T[u]))continue;
            ++left;
            for(int b=1;b<=4;b++)check(pays(T[piece(b,u,leaf)]));
        }
        cout<<"block "<<a<<" inputs "<<P[B].size()<<" second needed "<<left<<endl;
    }
}

// A state is either paid, replaced by a free state having no marker,
// or kept in the new antichain. A covered entry in that last case
// still returns true: later layers may not skip that context.
vector<int> load;
int maxLoad;
bool keep(Grid& out,Table& z,const Kids& x,int h,bool alias=false){
    if(pays(z))return false;
    for(int i:returnSet[z.tag])if(z.above(T[i]))return false;
    auto& y=out[z.tag];
    maxLoad=max(maxLoad,h);
    for(int i:y)if(z.above(T[i])){
        load[i]=max(load[i],h);
        return true;
    }
    erase_if(y,[&](int i){
        if(!T[i].above(z))return false;
        h=max(h,load[i]);
        return true;
    });
    int i=adopt(z,x,alias);
    load.resize(T.size());
    load[i]=h;
    y.push_back(i);
    return true;
}

// Flags 1..4 remember a genuine unary suffix. Flags 5..14 and
// 15..24 remember the first or second block, reading from below.
// The extra Q above the blocks certifies the cover-side entrance.
int advanceMark(int q,int s,int i,const Kids& x){
    if(x.empty()){
        int t=chain(q,s);
        if(t==1&&s==4)return -1;
        if(s>=5&&s%10!=4&&q==(s%2?B:J))return s+1;
        return t;
    }
    if(q==Q&&T[i].tag==B&&x.size()==1&&marks[x[0]].atom==1){
        if(s==24)return -1;
        return s==14?15:5;
    }
    return 0;
}

#ifdef MARGIN_CHECK_SKIPS
// Every skipped product needs a witness *for the current children*.
// Compare directly with finite cells. Do not use pays(), above(), the
// dominance of an earlier input, or the coarser counts of the next layer.
struct Witness{
    int increment;
    vector<pair<int,int>> required;
    Witness(int i,int gain):increment(gain){
        for(int j=0;j<N;j++)if(T[i].cells[j]!=none)
            required.emplace_back(j,T[i].cells[j]+gain);
        check(!required.empty());
    }
    bool fits(const Table& z)const{
        for(auto [j,bound]:required)if(z.cells[j]<bound)return false;
        return true;
    }
};
array<vector<Witness>,types> witnesses;
long long paidSkips,freeSkips;
void prepareWitnesses(){
    for(int q=0;q<types;q++){
        for(int i:P[q]){
            check(T[i].tag==q);
            witnesses[q].emplace_back(i,1);
        }
        for(int i:returnSet[q]){
            check(T[i].tag==q&&!marks[i].atom&&!marks[i].run);
            witnesses[q].emplace_back(i,0);
        }
    }
}
void verifySkip(int q,int i,Kids x){
    x.insert(x.begin(),i);
    auto z=product(q,x);
    check(z.tag==q);
    auto& choices=witnesses[q];
    for(auto& w:choices)if(w.fits(z)){
        if(w.increment)++paidSkips;
        else ++freeSkips;
        // Try the last successful witness first next time.
        if(&w!=&choices.front())swap(w,choices.front());
        return;
    }
    throw runtime_error("skipped input has no direct witness");
}
#endif

using Context=array<int,5>;
using Layer=array<Grid,25>;
void buildLayers(){
#ifdef MARGIN_CHECK_SKIPS
    prepareWitnesses();
#endif
    Layer live;
    load.resize(T.size());
    for(int q=0;q<types;q++)live[0][q]=P[q];
    // Only non-unary contexts without a special transition are cached.
    // todo[i] contains every context not already paid or returned for i.
    Grid old;
    vector<vector<Context>> todo(T.size());
    long long work=0,saved=0;
    for(int step=1;step<=limit;step++){
        Layer next;
        vector<Kids> lower(T.size());
        todo.resize(T.size());
        for(auto& layer:live)for(int p=0;p<types;p++)for(int i:layer[p]){
            auto& v=lower[i];
            if(reuseContexts)for(int j:old[p])if(T[i].above(T[j]))v.push_back(j);
            sort(v.begin(),v.end(),[&](int a,int b){return todo[a].size()<todo[b].size();});
            if(v.size()>4)v.resize(4);
        }
        for(int s=0;s<25;s++){
            auto& h=live[s];
            for(auto [q,p]:aliases)for(int i:h[p]){
                Table z=T[i];z.tag=q;z.decomp.clear();
                keep(next[s],z,{i},load[i],true);
            }
            for(auto& r:rules){
                int q=r.q,a=r.a,b=r.b;
                auto offer=[&](int i,Kids x,int fixed=0){
                    int t=advanceMark(q,s,i,x);
                    if(t<0)return;
                    check(x.size()<=4);
                    Context key{};
                    bool cache=reuseContexts&&!x.empty()&&!(q==Q&&x.size()==1&&marks[x[0]].atom==1);
                    if(cache){
                        key[0]=q;
                        for(int j=0;j<int(x.size());j++)key[j+1]=x[j]+1;
                        for(int k:lower[i]){
                            if(!binary_search(todo[k].begin(),todo[k].end(),key)){
#ifdef MARGIN_CHECK_SKIPS
                                verifySkip(q,i,x);
#endif
                                ++saved;
                                return;
                            }
                        }
                    }
                    // fixed counts compulsory free children, exclusive
                    // of the optional side cost (at most eleven).
                    int h=load[i]+(!role(q,0)&&q!=Rt);
                    check(fixed<=int(x.size()));
#ifdef MARGIN_CHARGES
                    h+=charge(r,x,fixed);
#else
                    if(!x.empty())h+=11+12*fixed;
#endif
                    x.insert(x.begin(),i);
                    ++work;
                    auto z=product(q,x);
                    if(keep(next[t],z,x,h)&&cache)todo[i].push_back(key);
                };
                for(auto& x:r.options){
                    bool negative=true;
                    for(int j:x)if(closeGroup({j})>=0)negative=false;
                    bool tight=negative&&(x.size()<2||closeGroup({x[0],x[1]})<0);
                    if(a<0){
                        // With no compulsory child, retain the live one.
                        if(x.size()<2||negative)for(int p:r.optional)for(int i:h[p]){
                            if(!x.empty()&&closeGroup({i})>0)continue;
                            if(x.size()==2&&(closeGroup({i,x[0]})>0||closeGroup({i,x[1]})>0))continue;
                            offer(i,x);
                        }
                        continue;
                    }
                    // Live child is compulsory.
                    if(b<0){
                        if(x.size()<2||negative)for(int i:h[a])offer(i,x);
                    }else if(tight){
                        for(int i:h[a])for(int j:freeSet[b]){
                            auto y=x;y.push_back(j);offer(i,y,1);
                        }
                        if(a!=b)for(int i:h[b])for(int j:freeSet[a]){
                            auto y=x;y.push_back(j);offer(i,y,1);
                        }
                    }
                    // Live child is optional. A neutral group using it
                    // allows return if at least two other children remain.
                    if(!tight)continue;
                    for(int p:r.optional)for(int i:h[p]){
                        int u=closeGroup({i});
                        if(u>0||(u==0&&(b>=0||!x.empty())))continue;
                        bool done=false;
                        for(int j:x){
                            int v=closeGroup({i,j});
                            if(v>0||(v==0&&(b>=0||x.size()>=2)))done=true;
                        }
                        if(done)continue;
                        if(x.size()>=2){
                            int v=closeGroup({i,x[0],x[1]});
                            if(v>0||(v==0&&b>=0))continue;
                            check(v==0);
                        }
                        for(int j:freeSet[a]){
                            Kids y=x;y.push_back(j);
                            if(b<0)offer(i,y,1);
                            else for(int k:freeSet[b]){y.push_back(k);offer(i,y,2);y.pop_back();}
                        }
                    }
                }
            }
        }
        for(auto& f:live)for(int p=0;p<types;p++)for(int i:f[p]){
            sort(todo[i].begin(),todo[i].end());
            old[p].push_back(i);
        }
        live=std::move(next);
        size_t count=0;
        for(auto& f:live)for(auto& v:f)count+=v.size();
        cout<<"step "<<step<<" states "<<count<<" products "<<work<<" cached "<<saved<<" load "<<maxLoad<<endl;
#ifdef MARGIN_CHECK_SKIPS
        check(paidSkips+freeSkips==saved);
        if(!count)cout<<"witnesses "<<paidSkips<<" "<<freeSkips<<endl;
#endif
        if(!count){
#ifdef MARGIN_CHARGES
            check(maxLoad<=108);
#else
            check(maxLoad<=226);
#endif
            return;
        }
    }
    check(false);
}

int main(){
    for(int i=0;i<=5;i++)stage(i);
    copies();
    test_pair();
    support.resize(T.size());
    for(auto& v:P)for(int i:v){
        for(int j=0;j<N;j++)if(T[i].cells[j]!=none)support[i].push_back(j);
        check(!support[i].empty());
    }
    cutoff=90;cap=40;
    chamber();
    twoPieces();
    marks.resize(T.size());
    buildFree();
#ifdef MARGIN_CHARGES
    charges();
#endif
    buildLayers();
    cout<<"retained products checked directly "<<verified<<endl;
}
