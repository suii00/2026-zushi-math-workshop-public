// OnePair.md, TwoPairs.md Saturation.md and Half.md. Exceptional pairs, arbitrary root.
#include "cycle_tables.hpp"
#if defined(BLACK_SINGLE) && !defined(SATURATE_Q)
#define SATURATE_Q
#endif
#if defined(SATURATE_Q) && !defined(TWO_Q)
#define TWO_Q
#endif

namespace {
#ifdef TWO_Q
constexpr int limit=2;
#else
constexpr int limit=1;
#endif
enum Single {A,B,Z,F,K,H,T,E,G,Wait,Seen,BarePair,SpecialPair,
#ifdef TWO_Q
#ifdef BLACK_SINGLE
             M1,MO,MB,
#endif
             Path,
#endif
             NS};
enum Pair {I,J,X,Y,V,II,
#ifdef TWO_Q
           MarkedStart,ExtendPath,
#endif
           NP};
array<array<Family<Table>,NS>,limit+1> single;
array<array<Family<Choice>,NP>,limit+1> paired;
Count products=0, outer_roots=0;

void root(const Table& t,Count& count,int g) {
    assert(words[1]=="D" && words[2]=="U" && slots[0]==make_pair(1,2));
    assert(t[W]>=-4);
    if(g<0)add_count(count);
}

// Count the exceptional pairs (optionally capped at two). A weaker table may forget
// occurrences but cannot increase their number.
template<class Array,class Item>
bool offer(Array& f,int marked,int type,const Item& item,int g){
    for(int j=0;j<marked;++j)
        for(auto& a:f[j][type].members)if(weak(a.t,item))return false;
    if(!f[marked][type].store(item,g))return false;
    for(int j=marked+1;j<=limit;++j)
        erase_if(f[j][type].members,[&](const auto&e){return weak(item,e.t);});
    return true;
}
#ifdef TWO_Q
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

#endif

bool outer(int g) {
    const Table i=leaf(true,true), b=leaf(false,false), r=leaf(true,false);
    Table bare;
    bare.fill(missing);
    bare[0]=bare[3]=-2;
    bare[1]=2;
    clip(bare);
#ifdef TWO_Q
    const Table top=Choice(r,b).close(b,i,4,0);
#endif
    const auto prev=single;
    const auto part=paired;
    bool changed=false;
    int dst=0;
    auto put=[&](Single c, Table t) {
        round_table(t,0);
        if(g<0)add_count(products);
        bool terminal=c==A || c==B || c==F || c==E || c==T || c==SpecialPair;
#ifdef BLACK_SINGLE
        terminal|=c==MO;
#endif
        if(terminal)root(t,outer_roots,g);
        changed|=offer(single,dst,c,t,g);
    };
    auto choose=[&](Pair c,Choice p) {
        round_choice(p,1);
        if(g<0)add_count(products);
        changed|=offer(paired,dst,c,p,g);
    };
    if(g<=0) {
        Table t=i;
        for(int k=0;k<N;++k)if(t[k]!=missing)t[k]-=k<W?1:2;
        changed|=single[0][T].store(t,g);
        put(A,square());
        dst=1;
#ifdef BLACK_SINGLE
        // A singleton has weight four. Its peg costs four when present.
        Table m;
        m.fill(missing);
        m[0]=m[3]=0;
        m[1]=4;
        clip(m);
        put(M1,m);
#endif
        put(Wait,bare);
        dst=0;
        for(Pair c:{I,II,X})choose(c,Choice(i,b));
        choose(J,Choice(r,b));
        if(g==0)return changed;
    }
    auto recent=[&](int h){return g<0||h==g-1;};
    for(dst=0;dst<=limit;++dst){
        for(const auto& [t,h]:prev[dst][Wait].members)if(recent(h))put(BarePair,combine(bare,t));
        for(const auto& [t,h]:prev[dst][Seen].members)if(recent(h))put(SpecialPair,combine(bare,t));
        for(const auto& [p,h]:part[dst][II].members)if(recent(h))put(G,p.close(b,r,0,4));
        for(const auto& [p,h]:part[dst][I].members)if(recent(h)) {
            put(F,p.close(b,i,0,0));
            put(Z,p.close(b,r,0,4));
#ifdef TWO_Q
            if(!dst)put(Path,p.close(b,r,0,4));
#endif
        }
        for(const auto& [p,h]:part[dst][V].members)if(recent(h)) {
            auto z=p.close(b,r,0,4);
            put(B,z);
#ifdef TWO_Q
            // Four-cycle with bare black points and a nontrivial
            // opposite white branch. Also use the path after a cut.
            auto t=move_quad(p), w=combine(top,z);
            for(int k=0;k<N;++k)t[k]=max(t[k],w[k]);
            clip(t);
            put(A,t);
#else
            put(K,z);
#endif
        }
#ifdef TWO_Q
        for(const auto& [p,h]:part[dst][MarkedStart].members)if(recent(h))put(K,p.close(b,r,0,4));
        for(const auto& [p,h]:part[dst][ExtendPath].members)if(recent(h)){
            auto z=p.close(b,r,0,4);
            put(K,z);
            put(Path,z);
        }
#endif
        for(const auto& [p,h]:part[dst][J].members)if(recent(h))put(H,p.close(b,i,4,0));
        for(const auto& [p,h]:part[dst][X].members)if(recent(h))put(A,p.close(b,i,0,0));
        for(const auto& [p,h]:part[dst][Y].members)if(recent(h))put(A,p.close(b,i,4,0));
    }
    for(int q=0;q<=limit;++q)for(int rbit=0;rbit<=limit;++rbit){
#ifndef SATURATE_Q
        if(q+rbit>limit)continue;
#endif
        dst=min(limit,q+rbit);
        // Each endpoint can receive any ordinary branch.
        // Seen and SpecialPair have a white child at one of the endpoints.
        if(q)for(Single c:{A,B,F,E,SpecialPair
#ifdef BLACK_SINGLE
                           ,MO
#endif
                           }){
            for(Single l:{Wait,Seen,BarePair,SpecialPair}){
                // At a pending exceptional endpoint, join an additional
                // exceptional branch only after the branches with no marks.
                if(q>1&&!rbit&&(l==Wait||l==Seen))continue;
                Single w=l;
                if(c==A)w=(l==Wait||l==Seen)?Seen:SpecialPair;
                for(const auto& a:prev[q][l].members)for(const auto& d:prev[rbit][c].members)
                    if(recent(max(a.generation,d.generation)))put(w,combine(a.t,d.t));
            }
        }
        using Rule=array<Single,3>;
        for(auto [l,u,w]:{
            Rule{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
            {Z,B,B},{Z,F,B},{Z,E,B},
            {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
#ifdef TWO_Q
            {Path,B,Path},{Path,F,Path},{Path,E,Path},{Path,SpecialPair,Path},
#endif
            {H,K,A},{T,G,T},{G,T,E},{G,T,G},{A,E,A},{B,E,B},{F,E,F},{Z,E,Z},
            {K,E,K},{Z,E,K},{G,A,G},{G,B,G},{G,F,G},{G,E,G},
#ifdef BLACK_SINGLE
            // MB starts with a designated black child. MO has any first child.
            {Path,MO,Path},
            {M1,A,MO},{M1,B,MO},{M1,F,MO},{M1,SpecialPair,MO},{M1,E,MO},
            {M1,B,MB},{M1,F,MB},{M1,SpecialPair,MB},
            {MB,A,MB},{MB,B,MB},{MB,F,MB},{MB,E,MB},{MB,SpecialPair,MB},
            {MO,A,MO},{MO,B,MO},{MO,F,MO},{MO,E,MO},{MO,SpecialPair,MO},
            {A,MB,A},{B,MO,B},{F,MO,F},{Z,MO,Z},{K,MO,K},{Z,MO,K},{G,MO,G},{Z,MO,B},
#endif
            {A,BarePair,A},{A,SpecialPair,A},{B,SpecialPair,B},{F,SpecialPair,F},{Z,SpecialPair,Z},
            {K,SpecialPair,K},{Z,SpecialPair,K},{G,SpecialPair,G},{Z,SpecialPair,B},
        }) {
            // At T process marked children last. At G one may have
            // to account for an omitted mark in a second T child.
            if(q&&!rbit&&l==T)continue;
            bool recover=q&&!rbit&&l==G&&u==T&&w==G;
#ifndef SATURATE_Q
            if(q+rbit+recover>limit)continue;
#endif
            dst=min(limit,q+rbit+recover);
            for(const auto& a:prev[q][l].members)for(const auto& d:prev[rbit][u].members)
                if(recent(max(a.generation,d.generation)))put(w,combine(a.t,d.t));
        }
        dst=min(limit,q+rbit);
        struct Extend {Pair l; Single u; Pair w;};
        for(auto [l,u,w]:{
            Extend{I,Z,I},{I,Z,V},{X,B,X},{J,B,J},{J,A,Y},{Y,A,Y},
#ifdef TWO_Q
            {I,Path,ExtendPath},{I,Z,MarkedStart},
#endif
            {J,F,J},{II,G,II},{X,E,X},{J,E,J},
            {I,E,I},{I,E,V},
#ifdef BLACK_SINGLE
            {I,MB,I},{I,MB,V},{X,MO,X},{J,MO,J},
#endif
            {I,BarePair,I},{I,BarePair,V},{I,SpecialPair,I},{I,SpecialPair,V},{X,SpecialPair,X},{J,SpecialPair,J},
        }) {
            // Process unmarked children first among children of the fixed color.
            bool sorted=l==II||l==I||l==X||(l==J&&w==J);
#ifdef TWO_Q
            if(w==MarkedStart&&!q)continue;
            if(w==ExtendPath||w==MarkedStart)sorted=false;
#endif
            if(q&&!rbit&&sorted)continue;
            for(const auto& a:part[q][l].members)for(const auto& d:prev[rbit][u].members)
                if(recent(max(a.generation,d.generation)))choose(w,a.t.append(d.t));
        }
    }
    return changed;
}

template<class Set>void sizes(const Set& a) {
    for(size_t k=0;k<a.size();++k)std::cout<<(k?" ":"")<<a[k].members.size();
    std::cout<<"\n";
}
}  // namespace

int main() {
    initialize_tables();
#ifdef TWO_Q
    build_quad();
#ifdef COMPLETE_PAIRS
    audit_quad();
#endif
#endif
    int h=0;
    while(outer(h)){++h;assert(h<120);}
#ifdef COMPLETE_PAIRS
    audit=true;
#endif
    assert(!outer(-1));
    std::cout<<"fixed "<<h<<"\n";
    std::cout<<"A B Z F K H T E G Wait Seen BarePair SpecialPair"
#ifdef TWO_Q
#ifdef BLACK_SINGLE
             <<" M1 MO MB"
#endif
             <<" Path"
#endif
             <<"\n";
    for(auto& f:single)sizes(f);
    std::cout<<"I J X Y V II"
#ifdef TWO_Q
             <<" MarkedStart ExtendPath"
#endif
             <<"\n";
    for(auto& f:paired)sizes(f);
    std::cout<<"products "<<products<<", roots "<<outer_roots<<"\n";
}
