// All.md. All rooted graphs, with arbitrary counts of special pairs and odd cycles.
#define ALL_Q
#include "cycle_tables.hpp"
#include <optional>

namespace {
// All.md. The alternating-path mark and the Q mark are independent.
enum Single {A,B,Z,F,K,H,T,E,G,Wait,
             Seen,BarePair,
             SpecialPair,AltPath,White,Black,NS};

constexpr Single first_closed=BarePair;
constexpr int endpoint_weight=2;
int occurrences(const Table& t){return t.q_used;}
Single after_child(Single l,Single c){
    if(c!=A&&c!=White)return l;
    return l<first_closed?Seen:SpecialPair;
}

int occurrences(const Choice& p){
    assert(occurrences(p.x)==occurrences(p.y));
    return occurrences(p.x);
}

enum Pair {I,J,X,Y,V,II,MarkedStart,ExtendPath,CW,CB,NP};
array<array<Family<Table>,NS>,2> single;
array<array<Family<Choice>,NP>,2> paired;
Count products=0, outer_roots=0, core_roots=0;

void root(const Table& t,Count& count,int g) {
    assert(words[1]=="D" && words[2]=="U" && slots[0]==make_pair(1,2));
    assert(t[W]>=-4);
    if(g<0)add_count(count);
}

// A weaker table may also forget a mark. It may never acquire one
// gratuitously, since two true marks exclude an unpaired joining edge.
template<class Array,class Item>
bool offer(Array& f,int marked,int type,const Item& item,int g){
    if(marked)for(auto& a:f[0][type].members)if(weak(a.t,item))return false;
    if(!f[marked][type].store(item,g))return false;
    if(!marked)erase_if(f[1][type].members,[&](const auto&e){return weak(item,e.t);});
    return true;
}
using Scores=array<array<int,W>,W>;
array<Scores,2> quad;
// Bit 1 is the entry, bits 2 and 4 are its adjacent black points.
// The opposite white point is represented by the word b.
// The terminal matching may be chosen either way.
int port(const string& a,const string& b,int empty){
    struct State{unsigned p,i,j;};
    vector<State> todo{{7,0,0}};
    int best=missing;
    bool seen[8][5][7]{};
    auto push=[&](unsigned m,unsigned i,unsigned j){todo.push_back({m,i,j});};
    while(!todo.empty()){
        auto [p,i,j]=todo.back();todo.pop_back();
        assert(i<=a.size() && a.size()<=4 && j<=b.size() && b.size()<=6 && p<8);
        if(seen[p][i][j])continue;
        seen[p][i][j]=true;
        int vacant=(p&2?0:1)+(p&4?0:1);
        if(i==a.size()&&j==b.size()&&vacant>=int(p&1)+1-empty)
            best=max(best,(p&1?3:-1)-4*empty);
        if(i<a.size()&&a[i]==((p&1)?'D':'C'))push(p^1,i+1,j);
        for(unsigned x:{2,4}){
            unsigned y=6^x;
            if((p&1)&&(p&x)&&!(p&y))push(p^7,i,j);
            if((p&1)&&i<a.size()&&a[i]==((p&x)?'U':'L'))push(p^1^x,i+1,j);
            if(j==b.size())continue;
            // An internal neighbor of the opposite white point
            // completes these jumps when b[j] is L or U.
            if(b[j]==((p&x)?'L':'U'))push(p^x,i,j+1);
            if((p&x)&&b[j]==((p&1)?'C':'D'))push(p^x^1,i,j+1);
            if((p&x)&&!(p&y)&&b[j]=='D')push(p^6,i,j+1);
        }
    }
    return best;
}
#ifdef COMPLETE_PAIRS
// Rebuild each four-cycle transition by projecting legal jumps on
// a five-vertex graph to the three vertices retained by the checker.
// Bits 8 and 16 represent the opposite point and a generic child.
void audit_quad(){
    struct Edge {char root, opposite; int mask;};
    array<vector<Edge>,8> adj;
    auto edge=[](int x,int y){
        if(x==1)return y==2||y==4;
        if(x==8)return y==2||y==4||y==16;
        if(x==16)return y==8;
        return y==1||y==8;
    };
    for(int p=0;p<8;++p){
        adj[p].push_back({(p&1)?'D':'C',0,p^1});
        for(int x:{2,4})if(p&1)adj[p].push_back({(p&x)?'U':'L',0,p^1^x});
    }
    for(int p=0;p<32;++p)for(int x:{1,2,4,8,16})if(p&x)
        for(int y:{1,2,4,8,16})if(edge(x,y)&&(p&y))
            for(int z:{1,2,4,8,16})if(edge(y,z)&&!(p&z)){
                int q=p^x^y^z;
                char label=0;
                if((p^q)&16)label=(p&16)?'U':'L';
                else if((p^q)&8)label=(p&8)?'D':'C';
                adj[p&7].push_back({0,label,q&7});
            }
    auto replay=[&](const string& a,const string& b,int empty){
        using State=array<int,3>;
        set<State> visited;
        vector<State> todo{{7,0,0}};
        int best=missing;
        while(!todo.empty()){
            State s=todo.back();todo.pop_back();
            if(!visited.insert(s).second)continue;
            auto [p,i,j]=s;
            if(i==int(a.size())&&j==int(b.size()))for(int x:{2,4}){
                // Match the entry to x and the opposite point to 6^x.
                if((p&1)&&(p&x))continue;
                if(!empty&&(p&(6^x)))continue;
                best=max(best,3-4*int(!(p&1))-4*empty);
            }
            for(auto [u,v,q]:adj[p]){
                if(u&&(i==int(a.size())||u!=a[i]))continue;
                if(v&&(j==int(b.size())||v!=b[j]))continue;
                todo.push_back({q,i+int(u!=0),j+int(v!=0)});
            }
        }
        return best;
    };
    for(int e=0;e<2;++e)for(int i=0;i<W;++i)for(int j=0;j<W;++j)
        for(const auto& b:expand(words[j],6))assert(replay(words[i],b,e)==port(words[i],b,e));
}
#endif

void build_quad(){
    for(int e=0;e<2;++e)for(int i=0;i<W;++i)for(int j=0;j<W;++j){
        int v=missing;
        for(auto& w:expand(words[j],6))v=max(v,port(words[i],w,e));
        quad[e][i][j]=v;
    }
}
Table move_quad(const Choice& i){
    Table t;
    t.q_used=occurrences(i);
    t.fill(missing);
    for(int x=0;x<W;++x)for(int k=0;k<W;++k)
        t[x]=max({t[x],both(quad[0][x][k],i.x[k]),both(quad[1][x][k],i.y[k])});
    for(int x=0;x<N;++x){
        auto [a,b]=x<W?pair{x,x}:slots[x-W];
        for(int k=0;k<W;++k)for(int l=0;l<W;++l){
            int v=max({both(both(quad[0][a][k],quad[0][b][l]),sum_bound(i.x,k,l)),
                       both(both(quad[1][a][k],quad[1][b][l]),sum_bound(i.y,k,l)),
                       both(both(quad[0][a][k],quad[1][b][l]),i.sum_mixed(k,l)),
                       both(both(quad[1][a][k],quad[0][b][l]),i.sum_mixed(l,k))});
            if(v!=missing)t[x]=max(t[x],x<W?ceil_half(v):v);
        }
    }
    clip(t);round_table(t,0);
    return t;
}


bool outer(int g) {
    const Table i=leaf(true,true), b=leaf(false,false), r=leaf(true,false);
    // An ordinary endpoint of Q is penalized by four when occupied.
    Table bare;
    bare.fill(missing);
    bare[0]=bare[3]=endpoint_weight-4;
    bare[1]=endpoint_weight;
    clip(bare);
    const Table top=bare;
    const Table short_root=Choice(r,b).close(b,i,4,0);
    // The child endpoint alone introduces a Q mark.
    bare.q_used=1;
    const auto prev=single;
    const auto part=paired;
    bool changed=false;
    int dst=0;
    auto put=[&](Single c, Table t) {
        round_table(t,endpoint_weight%2 && c>=Wait && c<first_closed);
        if(g<0)add_count(products);
        if (c==A || c==B || c==F || c==E || c==T || c==SpecialPair) root(t,outer_roots,g);
        changed|=offer(single,dst,c,t,g);
    };
    auto choose=[&](Pair c,Choice p) {
        round_choice(p,c<CW);
        if(g<0)add_count(products);
        changed|=offer(paired,dst,c,p,g);
    };
    if(g<=0) {
        Table t=i;
        for(int k=0;k<N;++k)if(t[k]!=missing)t[k]-=k<W?1:2;
        changed|=single[1][T].store(t,g);
        put(A,square());
        put(Wait,bare);
        for(Pair c:{I,II,X})choose(c,Choice(i,b));
        choose(J,Choice(r,b));
        Table wx,we,bx,be;
        for(Table* a:{&wx,&we,&bx,&be})a->fill(missing);
        wx[0]=wx[3]=2;
        wx[1]=we[1]=-2;
        bx[0]=bx[3]=bx[1]=be[1]=0;
        choose(CW,Choice(wx,we));
        choose(CB,Choice(bx,be));
        if(g==0)return changed;
    }
    auto recent=[&](int h){return g<0||h==g-1;};
    // On matching a pending root to its parent, the alternating mark passes
    // across the matching edge, including on a black-black pair.
    for(dst=0;dst<2;++dst){
        for(const auto& [t,h]:prev[dst][Wait].members)if(recent(h)){
            put(first_closed,combine(top,t));
        }
        for(const auto& [t,h]:prev[dst][Seen].members)if(recent(h))
            put(SpecialPair,combine(top,t));
        for(const auto& [p,h]:part[dst][II].members)if(recent(h))put(G,p.close(b,r,0,4));
        for(const auto& [p,h]:part[dst][I].members)if(recent(h)) {
            put(F,p.close(b,i,0,0));
            put(Z,p.close(b,r,0,4));
            if(!occurrences(p))put(AltPath,p.close(b,r,0,4));
        }
        for(const auto& [p,h]:part[dst][V].members)if(recent(h)) {
            auto z=p.close(b,r,0,4);
            put(B,z);
            auto t=move_quad(p), v=combine(short_root,z);
            assert(occurrences(t)==occurrences(v));
            for(int k=0;k<N;++k)t[k]=max(t[k],v[k]);
            clip(t);
            // The matched neighbor of the entry has no outside child.
            const int old=dst;
            dst=0;
            put(A,t);
            dst=old;
        }
        for(const auto& [p,h]:part[dst][MarkedStart].members)if(recent(h))put(K,p.close(b,r,0,4));
        for(const auto& [p,h]:part[dst][ExtendPath].members)if(recent(h)){
            auto z=p.close(b,r,0,4);
            put(K,z);put(AltPath,z);
        }
        for(const auto& [p,h]:part[dst][J].members)if(recent(h))put(H,p.close(b,i,4,0));
        for(const auto& [p,h]:part[dst][X].members)if(recent(h))put(A,p.close(b,i,0,0));
        for(const auto& [p,h]:part[dst][Y].members)if(recent(h))put(A,p.close(b,i,4,0));
    }
    for(int q=0;q<2;++q)for(int rbit=0;rbit<2;++rbit){
        for(Single c:{A,B,F,E,White,Black,SpecialPair}){
            for(int w=Wait;w<=SpecialPair;++w){
                bool pending=w<first_closed;
                if((pending&&q&&!rbit)||(!pending&&q&&rbit))continue;
                dst=pending?(q||rbit):q;
                auto out=after_child(static_cast<Single>(w),c);
                for(const auto& a:prev[q][w].members)for(const auto& d:prev[rbit][c].members)
                    if(recent(max(a.generation,d.generation)))
                        put(out,combine(a.t,d.t));
            }
        }
        using Rule=array<Single,3>;
        for(auto [l,u,w]:{
            Rule{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
            {Z,B,B},{Z,F,B},{Z,E,B},
            {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
            {AltPath,B,AltPath},{AltPath,F,AltPath},{AltPath,E,AltPath},
            {AltPath,SpecialPair,AltPath},{AltPath,Black,AltPath},
            {H,K,A},{T,G,T},{G,T,E},{G,T,G},{A,E,A},{B,E,B},{F,E,F},{Z,E,Z},
            {K,E,K},{Z,E,K},{G,A,G},{G,B,G},{G,F,G},{G,E,G},
            {A,Black,A},{B,Black,B},{F,Black,F},{Z,Black,Z},{K,Black,K},
            {Z,Black,K},{G,Black,G},{Z,Black,B},
            {A,BarePair,A},
            {A,SpecialPair,A},{B,SpecialPair,B},{F,SpecialPair,F},{Z,SpecialPair,Z},
            {K,SpecialPair,K},{Z,SpecialPair,K},{G,SpecialPair,G},{Z,SpecialPair,B},
            {Z,White,B},{Z,White,Z},{B,White,B},{G,White,G},
        }) {
            // Two marked roots would give an augmenting path.
            if(q&&rbit)continue;
            dst=q;
            for(const auto& a:prev[q][l].members)for(const auto& d:prev[rbit][u].members)
                if(recent(max(a.generation,d.generation))){
                    // At unpaired T process children without Q marks first.
                    if(occurrences(a.t)&&!occurrences(d.t)&&l==T)continue;
                    put(w,combine(a.t,d.t));
                }
        }
        struct Extend {Pair l; Single u; Pair w;};
        for(auto [l,u,w]:{
            Extend{I,Z,I},{I,Z,V},{X,B,X},{J,B,J},{J,A,Y},{Y,A,Y},
            {I,AltPath,ExtendPath},{I,Z,MarkedStart},
            {J,F,J},{II,G,II},{X,E,X},{J,E,J},
            {I,E,I},{I,E,V},{I,Black,I},{I,Black,V},
            {J,Black,J},{X,Black,X},{J,White,Y},{Y,White,Y},
            {I,BarePair,I},{I,BarePair,V},{CW,BarePair,CW},
            {I,SpecialPair,I},{I,SpecialPair,V},{X,SpecialPair,X},{J,SpecialPair,J},
            {CW,SpecialPair,CW},{CB,SpecialPair,CB},
            {CW,Z,CW},{CW,E,CW},{CB,A,CB},{CB,B,CB},{CB,F,CB},{CB,E,CB}
        }) {
            // Every cycle vertex can be exposed. For pending vertices
            // of fixed child color, process unmarked children first.
            if((q||rbit)&&l>=CW)continue;
            // The continuation of an even path is attached last.
            if(q&&!rbit&&((l==I&&w!=ExtendPath&&w!=MarkedStart)||l==X||(l==J&&w==J)))continue;
            dst=q||rbit;
            for(const auto& a:part[q][l].members)for(const auto& d:prev[rbit][u].members)
                if(recent(max(a.generation,d.generation))){
                    if(l==II&&occurrences(a.t)&&!occurrences(d.t))continue;
                    if(w==MarkedStart&&!occurrences(a.t))continue;
                    choose(w,a.t.append(d.t));
                }
        }
    }
    return changed;
}

enum Path {
    Wbare,Wother,Bbare,Bother,Special,Regular,
    ChainW,ChainB,NormalW,NormalB,FreeW,FreeB,Tip,TurnW,TurnB,
    One,Two,Three,Four,Five,Six,EndW,EndB,
    Stub,Outer,Near,Far,NonBareReg,SafePair,SafeB,SafeW,LongW,FarCold,WnotPlain,ColdB,ColdSafePair,ColdSafeB,ColdLongW,NearOther,ShortOther,NC
};
array<Family<Choice>,NC> path;

// The empty word is present, or the table equals that of a cycle
// white with a single undecorated Z pair.
bool closeby(const Choice& z){
    const Table i=leaf(true,true), b=leaf(false,false), r=leaf(true,false);
    Table wx,we;
    wx.fill(missing);we.fill(missing);
    wx[0]=wx[3]=2;
    wx[1]=we[1]=-2;
    auto v=Choice(wx,we).append(Choice(i,b).close(b,r,0,4));round_choice(v,0);
    return z.x[0]!=missing || (weak(z,v)&&weak(v,z));
}
// On a short exceptional cycle cut one edge, leave
// a chosen endpoint empty if needed, and attach the arms in either order.
// Edge index n-1 is the black-black edge. mid is the entry vertex.
struct Arms {
    bool vacant;
    optional<Choice> first,second;
};
Choice require_vacant(Choice p){
    p.x=p.y;
    for(int k=0;k<R;++k)p.mix[k]=k<W?both(p.y[k],p.y[k]):p.y[unordered_slot(k)];
    return p;
}
vector<Arms> build_arms(const vector<Choice>& base,int mid=-1){
    const int n=static_cast<int>(base.size());
    if(mid<0)mid=n/2;
    assert((n>=3&&n<=9&&n%2==1)&&mid>0&&mid<n-1);
    vector<Arms> arms;
    for(int cut=0;cut<n;++cut)for(int vacant=0;vacant<(cut==n-1?1:2);++vacant){
        auto nodes=base;
        const int forced=cut==n-1?-1:cut+vacant;
        if(forced>=0)nodes[forced]=require_vacant(nodes[forced]);
        auto side_arm=[&](int side)->optional<Choice>{
            int start=side==1?cut:(cut+1)%n;
            if(start==mid)return nullopt;
            auto z=nodes[start];
            for(int distance=0;distance<n;++distance){
                int v=(start-side+n)%n;
                int e=side==1?v:start;
                if(v==mid){assert(e!=n-1);return z;}
                z=e==n-1?nodes[v].append(z.x):inner(nodes[v],z);
                round_choice(z,0);
                start=v;
            }
            assert(false);
            return nullopt;
        };
        arms.push_back({forced==mid,side_arm(1),side_arm(-1)});
    }
    return arms;
}
Table small(const vector<Arms>& arms,const Choice& center){
    Table best;
    best.fill(missing);
    bool first=true;
    auto append=[](Choice& x,const optional<Choice>& child){
        if(child){x=inner(x,*child);round_choice(x,0);}
    };
    for(const auto& a:arms)for(bool rev:{false,true}){
        Choice x=a.vacant?require_vacant(center):center;
        append(x,rev?a.second:a.first);
        append(x,rev?a.first:a.second);
        if(first)best.q_used=occurrences(x);
        first=false;
        assert(occurrences(best)==occurrences(x));
        for(int k=0;k<N;++k)best[k]=max(best[k],x.x[k]);
        clip(best);
    }
    assert(!first);
    return best;
}
bool special_cb(const Choice& x){
    bool extra=occurrences(x)&&x.x[2]==missing&&x.x[W]==0;
    return (x.x[W]==-4||extra)&&x.x[1]>=2;
}
bool marked_white(const Choice& x){
    return occurrences(x)&&x.x[W]==0&&all_of(x.x.begin(),x.x.begin()+W,[](int n){return n==missing;});
}
bool plain_white(const Choice& x){return !occurrences(x)&&x.x[0]!=missing;}
bool plain_black(const Choice& x){return x.x[0]!=missing&&!special_cb(x);}
bool open_white(const Choice& t){return plain_white(t)||marked_white(t);}
Choice pair_join(const Choice&a,const Choice&b){
    auto v=inner(a,b);
    round_choice(v,0);
    return v;
}
// Each arm is a single B0 or reads B0 (W0|W1) B0 (W0 B0)* from the distant end.
// For lengths at least 5 and 1, cut between the first two points of
// the left arm seen from the center. Leave its nearest B0 empty.
// LeftArm: normal left, reversed left up to v_2, the choice at v_1.
// Across: normal left and right, and the path across the black-black edge.
struct ThreeWays{Choice a,b,c;};
bool weak(const ThreeWays&x,const ThreeWays&y){return weak(x.a,y.a)&&weak(x.b,y.b)&&weak(x.c,y.c);}
enum Side {LeftArm,Across};
array<Family<ThreeWays>,2> double_arm;
template<class Enter> bool two_arms(int g,Enter enter){
    bool changed=false;
    const auto prev=double_arm;
    const auto& cw=paired[0][CW];const auto& cb=paired[0][CB];
    auto recent=[&](int k){return g<0||k==g-1;};
    auto put=[&](Side side,ThreeWays p){
        if(g<0)add_count(products);
        changed|=double_arm[side].store(p,g);
    };
    const Entry<Choice>* B0=nullptr;const Entry<Choice>* W0=nullptr;
    for(const auto& a:cb.members)if(plain_black(a.t)){assert(!B0);B0=&a;}
    for(const auto& a:cw.members)if(plain_white(a.t)){assert(!W0);W0=&a;}
    if(g<0)assert(B0&&W0);
    if(!B0||!W0)return changed;
    const auto& j=B0->t;const auto& w=W0->t;
    int last=max(B0->generation,W0->generation);
    auto extend=[&](const Choice& p){return pair_join(j,pair_join(w,p));};
    for(const auto& c:cw.members)if(recent(max(last,c.generation)))
        enter(White,small(build_arms({j,c.t,j},1),c.t));
    for(const auto& a:cw.members)if(open_white(a.t)){
        auto n=pair_join(j,pair_join(a.t,j));
        int base=max(a.generation,last);
        if(recent(base))put(LeftArm,{extend(n),pair_join(j,w),a.t});
        vector<Arms> five;
        for(const auto& c:cw.members)if(recent(max(base,c.generation))){
            if(five.empty())five=build_arms({j,a.t,j,c.t,j},3);
            enter(White,small(five,c.t));
        }
        for(const auto& d:cw.members)if(open_white(d.t)){
            vector<Arms> seven;
            for(const auto& c:cw.members)if(recent(max({base,c.generation,d.generation}))){
                if(seven.empty())seven=build_arms({j,a.t,j,c.t,j,d.t,j});
                enter(White,small(seven,c.t));
            }
        }
        for(const auto& d:prev[LeftArm].members)if(recent(max(base,d.generation))){
            auto tip=pair_join(j,pair_join(d.t.c,d.t.b));
            auto branch=j.append(tip.x);round_choice(branch,0);
            put(Across,{d.t.a,n,pair_join(j,pair_join(a.t,branch))});
        }
    }
    for(const auto& a:prev[LeftArm].members)if(recent(max(last,a.generation))){
        put(LeftArm,{extend(a.t.a),extend(a.t.b),a.t.c});
        auto tip=pair_join(j,pair_join(a.t.c,a.t.b));
        auto branch=j.append(tip.x);
        round_choice(branch,0);
        put(Across,{a.t.a,j,branch});
    }
    for(const auto& a:prev[Across].members){
        const auto& p=a.t;
        if(recent(max(last,a.generation)))put(Across,{p.a,extend(p.b),extend(p.c)});
        for(const auto& c:cw.members)if(recent(max({last,a.generation,c.generation}))){
            auto t=inner(pair_join(c.t,p.a),p.b).x;
            auto merge=[&](const Choice& a,const Choice& b){
                auto s=inner(pair_join(c.t,a),b).x;
                t.q_used=min(t.q_used,s.q_used);
                for(int k=0;k<N;++k)t[k]=max(t[k],s[k]);
            };
            merge(p.b,p.a);
            merge(require_vacant(j),p.c);
            merge(p.c,require_vacant(j));
            clip(t);enter(White,t);
        }
    }
    return changed;
}

bool cycle(int g) {
    const auto prev=path;
    bool changed=false;
    auto put=[&](Path c,Choice p){
        round_choice(p,0);
        if(g<0)add_count(products);
        changed|=path[c].store(p,g);
    };
    auto enter=[&](Single c,Table t){
        round_table(t,0);
        lift(t);
        if(g<0)add_count(products);
        root(t,core_roots,g);
        changed|=single[1][c].store(t,g);
    };
    const auto& cw=paired[0][CW];
    const auto& cb=paired[0][CB];
    {
        for(const auto& z:cw.members) if(g<0 || z.generation==g-1) {
            put(z.t.x[0]==missing?Wother:Wbare,z.t);
            put(FreeW,z.t);
            put(closeby(z.t)?Near:Far,z.t);
            if(marked_white(z.t))assert(!closeby(z.t));
            if(!closeby(z.t)&&!marked_white(z.t))put(FarCold,z.t);
            if(!plain_white(z.t))put(WnotPlain,z.t);
            if(!plain_white(z.t)&&closeby(z.t))put(NearOther,z.t);
        }
        for(const auto& z:cb.members) if(g<0 || z.generation==g-1) {
            put(z.t.x[0]==missing?Bother:Bbare,z.t);
            bool special=special_cb(z.t);
            if(g<0&&z.t.x[0]!=missing)assert(!special);
            put(special?Special:Regular,z.t);
            if(!special&&z.t.x[0]==missing)put(NonBareReg,z.t);
        }
        if(g==0)return changed;
    }
    auto recent=[&](int h){return g<0||h==g-1;};
    using List=Family<Choice>;
    auto join=[&](const List& l,const List& r,Path out){
        for(const auto& a:l.members)for(const auto& d:r.members)
            if(recent(max(a.generation,d.generation)))put(out,inner(a.t,d.t));
    };
    auto connect=[&](const List& l,const List& r,Single out){
        for(const auto& a:l.members)for(const auto& d:r.members)
            if(recent(max(a.generation,d.generation)))enter(out,inner(a.t,d.t).x);
    };
    // Unrestricted arms. Normal arms have a regular far endpoint.
    join(cw,cb,ChainW);
    join(cw,prev[ChainB],ChainW);
    join(cb,prev[ChainW],ChainB);
    join(cw,prev[Regular],NormalW);
    join(cw,prev[NormalB],NormalW);
    join(cw,prev[NormalB],LongW);
    join(cb,prev[NormalW],NormalB);
    connect(prev[NormalW],prev[NonBareReg],White);
    connect(prev[ColdLongW],prev[Bbare],White);
    // Recognize all regular arms except Bbare + (Near + Bbare)
    // for a white entry, or Wbare followed by that arm at a black entry.
    join(prev[Far],prev[Regular],SafePair);
    join(prev[Near],prev[NonBareReg],SafePair);
    join(cw,prev[NormalB],SafePair);
    join(prev[Bbare],prev[SafePair],SafeB);
    join(prev[Bother],prev[NormalW],SafeB);
    // ColdB has length at least three and does not have the form
    // B0 (W0|W1) B0 (W0 B0)*.
    join(prev[Bother],prev[NormalW],ColdB);
    join(prev[Bbare],prev[ColdSafePair],ColdB);
    join(prev[NearOther],prev[Bbare],ShortOther);
    join(prev[Bbare],prev[ShortOther],ColdB);
    join(prev[FarCold],prev[Regular],ColdSafePair);
    join(cw,prev[NonBareReg],ColdSafePair);
    join(cw,prev[ColdB],ColdSafePair);
    join(prev[WnotPlain],prev[NormalB],ColdSafePair);
    join(prev[Bother],prev[NormalW],ColdSafeB);
    join(prev[Bbare],prev[ColdSafePair],ColdSafeB);
    join(cw,prev[ColdB],ColdLongW);
    connect(prev[ColdLongW],prev[SafeB],White);
    connect(prev[LongW],prev[ColdSafeB],White);
    changed|=two_arms(g,enter);
    join(cw,prev[Regular],SafeW);
    join(prev[Wother],prev[NormalB],SafeW);
    join(prev[Wbare],prev[SafeB],SafeW);
    connect(prev[NormalB],prev[SafeW],Black);
    // Only Bbare is repeated without making independent choices.
    assert(prev[Bbare].members.size()<=1);
    for(const auto& j:prev[Bbare].members)assert(!occurrences(j.t));
    assert(prev[Wbare].members.size()<=3 && prev[Near].members.size()<=4);
    const auto& near=prev[Near].members;
    for(auto& j:prev[Bbare].members)for(size_t u=0;u<near.size();++u)
        for(size_t v=u;v<near.size();++v){
            const auto& a=near[u];
            const auto& b=near[v];
            int last=max({j.generation,a.generation,b.generation});
            auto& t=j.t;
            vector<Arms> seven;
            for(auto& w:cw.members)if(recent(max(last,w.generation))){
                if(seven.empty())seven=build_arms({t,a.t,t,w.t,t,b.t,t});
                enter(White,small(seven,w.t));
            }
            for(auto& w:prev[Wbare].members)for(auto& x:prev[Wbare].members){
                vector<Arms> nine;
                for(auto& z:cb.members)
                    if(recent(max({last,w.generation,x.generation,z.generation}))){
                        if(nine.empty())nine=build_arms({t,a.t,t,w.t,z.t,x.t,t,b.t,t});
                        enter(Black,small(nine,z.t));
                    }
            }
        }
    // Keep the black-black edge. Its other endpoint must be empty.
    for(const auto& a:prev[Special].members)for(const auto& d:cb.members)
        if(recent(max(a.generation,d.generation)))put(Tip,a.t.append(d.t.y));
    join(cb,prev[FreeW],FreeB);
    join(cw,prev[FreeB],FreeW);
    join(cw,prev[Tip],TurnW);
    join(cw,prev[TurnB],TurnW);
    join(cb,prev[TurnW],TurnB);
    connect(prev[FreeW],prev[Tip],White);
    connect(prev[FreeW],prev[TurnB],White);
    connect(prev[TurnB],prev[FreeW],Black);
    // The entry is an endpoint. Inspect a prefix of up to five vertices.
    connect(prev[Bother],prev[ChainW],Black);
    join(prev[Wother],cb,One);
    join(prev[Wother],prev[ChainB],One);
    connect(prev[Bbare],prev[One],Black);
    join(prev[Bother],prev[ChainW],Two);
    join(prev[Wbare],prev[Two],Three);
    connect(prev[Bbare],prev[Three],Black);
    // The exceptional triangle. All three cuts are available to each game.
    for(const auto& a:prev[Bbare].members)for(const auto& w:prev[Wbare].members)
        for(const auto& b:prev[Bother].members)
            if(recent(max({a.generation,w.generation,b.generation}))){
                const auto& j0=a.t;const auto& x=w.t;const auto& j1=b.t;
                auto cw=inner(x,j1);round_choice(cw,0);
                auto t=inner(j0,cw).x;
                auto update=[&](const Table& z){
                    for(int k=0;k<N;++k)t[k]=max(t[k],z[k]);
                    clip(t);
                };
                auto joint=[](const Table& p,const Table& q){
                    auto r=combine(p,q);round_table(r,0);return r;
                };
                update(joint(joint(j0.x,x.y),j1.x));
                update(joint(joint(j0.x,j1.x),x.y));
                update(joint(joint(j0.y,x.x),j1.y));
                update(joint(joint(j0.y,j1.y),x.x));
                update(joint(j0.y,inner(j1,x).x));
                update(joint(j0.x,joint(j1.x,x.y)));
                auto left=j0.append(j1.y);round_choice(left,0);update(inner(left,x).x);
                update(joint(inner(j0,x).x,j1.y));
                enter(Black,t);
            }

    join(prev[Wbare],prev[Bbare],Four);
    connect(prev[Bbare],prev[Four],Black);
    join(prev[Bbare],prev[One],Five);
    join(prev[Wbare],prev[Five],Six);
    connect(prev[Bbare],prev[Six],Black);
    // Four specified representatives at the start. In the five-cycle
    // with all five of this type, retain the original cut instead.
    join(prev[Bbare],prev[Four],Stub);
    join(prev[Bother],prev[Four],EndB);
    join(prev[Wbare],prev[Stub],Outer);
    connect(prev[Bbare],prev[Outer],Black);
    join(cw,prev[Stub],EndW);
    join(cw,prev[EndB],EndW);
    join(cb,prev[EndW],EndB);
    for(const auto& a:prev[Bbare].members)for(const auto& w:prev[Wbare].members)
        for(const auto& b:prev[EndB].members)
            if(recent(max({a.generation,w.generation,b.generation}))) {
                auto t=combine(a.t.x,w.t.y);
                round_table(t,0);
                enter(Black,combine(t,b.t.x));
            }
    return changed;
}

template<class Set>void sizes(const Set& a) {
    for(size_t k=0;k<a.size();++k)std::cout<<(k?" ":"")<<a[k].members.size();
    std::cout<<"\n";
}

// Hand just the new colors or the new completed cycles to the other phase.
template<class Matrix> Count prepare(Matrix& families,size_t first) {
    Count fresh=0;
    for(auto& m:families)for(size_t k=0;k<m.size();++k)
        for(auto& a:m[k].members) {
            bool recent=k>=first && a.generation>=0;
            if(recent)add_count(fresh);
            a.generation=recent?0:-2;
        }
    return fresh;
}
}  // namespace

int main() {
    initialize_tables();
    build_quad();
#ifdef COMPLETE_PAIRS
    audit_quad();
#endif
    for(int pass=0;;++pass) {
        assert(pass<80);
        int h=pass?1:0;
        while(outer(h)) {
            ++h;assert(h<120);
            for(auto& v:paired)for(auto& c:v)assert(c.members.size()<2100);
        }
        prepare(single,NS);
        Count fresh=prepare(paired,CW);
        std::cout<<"outer "<<pass<<" generation "<<h<<" new colors "<<fresh<<std::endl;
        if(!fresh)break;
        int g=1;
        while(cycle(g)) {
            ++g;assert(g<120);
            for(auto& c:path)assert(c.members.size()<2100);
        }
        prepare(paired,NP);
        for(auto& v:path)for(auto& a:v.members)a.generation=-2;
        for(auto& v:double_arm)for(auto& a:v.members)a.generation=-2;

        fresh=prepare(single,White);
        std::cout<<"cycle "<<pass<<" generation "<<g<<" new entries "<<fresh<<std::endl;
        if(!fresh)break;
    }
#ifdef COMPLETE_PAIRS
    audit=true;
#endif
    std::cout<<"verify outer"<<std::endl;
    assert(!outer(-1));
    std::cout<<"verify cycles after "<<products<<" products"<<std::endl;
    assert(!cycle(-1));
    std::cout<<"A B Z F K H T E G Wait "
               "Seen BarePair "
               "SpecialPair AltPath White Black\n";
    for(auto& f:single)sizes(f);
    std::cout<<"I J X Y V II MarkedStart ExtendPath CW CB\n";
    for(auto& f:paired)sizes(f);
    std::cout<<"Wbare Wother Bbare Bother Special Regular ChainW ChainB"
               " NormalW NormalB FreeW FreeB Tip TurnW TurnB One ... Six EndW EndB Stub Outer"
               " Near Far NonBareReg SafePair SafeB SafeW LongW"
               " FarCold WnotPlain ColdB ColdSafePair ColdSafeB ColdLongW NearOther ShortOther\n";
    sizes(path);
    std::cout<<"double arm left across\n";
    sizes(double_arm);
    std::cout<<"products "<<products<<", cycle roots "<<core_roots
             <<", other roots "<<outer_roots<<"\n";
    return 0;
}
