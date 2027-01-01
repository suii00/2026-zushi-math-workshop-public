// OddCycleGap.md. Odd cycles with a single black-black edge, arbitrary root.
#include "cycle_tables.hpp"

#if defined(PROTECTED_Q) && defined(ONE_Q)
#error "Choose one Q rule."
#endif

namespace {
// Protected.md adds an independent set of selected Q endpoints.
enum Single {A,B,Z,F,K,H,T,E,G,Wait,
#ifdef PROTECTED_Q
             ProtectedWait,
#elif defined(ONE_Q)
             Seen,BarePair,
#endif
             SpecialPair,White,Black,NS};
// OnePairCycles.md distinguishes Q from an alternating-path mark.
#ifdef ONE_Q
constexpr Single first_closed=BarePair;
constexpr int endpoint_weight=2;
int occurrences(const Table& t){return t.q_used;}
Single after_child(Single l,Single c){
    if(c!=A&&c!=White)return l;
    return l<first_closed?Seen:SpecialPair;
}
#else
constexpr Single first_closed=SpecialPair;
constexpr int endpoint_weight=3;
int occurrences(const Table&){return 0;}
Single after_child(Single l,Single){return l;}
#endif

int occurrences(const Choice& p){
    assert(occurrences(p.x)==occurrences(p.y));
    return occurrences(p.x);
}
template<class... Pieces>bool allowed(const Pieces&... a){
    return (occurrences(a)+...)<=1;
}

enum Pair {I,J,X,Y,V,II,CW,CB,NP};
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
bool outer(int g) {
    const Table i=leaf(true,true), b=leaf(false,false), r=leaf(true,false);
    // An ordinary endpoint of Q is penalized by four when occupied.
    Table bare;
    bare.fill(missing);
    bare[0]=bare[3]=endpoint_weight-4;
    bare[1]=endpoint_weight;
    clip(bare);
    const Table top=bare;
#ifdef ONE_Q
    // The child endpoint alone introduces the occurrence of Q.
    bare.q_used=1;
#endif
#ifdef PROTECTED_Q
    // A selected endpoint has weight one, with no penalty when occupied.
    const Table selected=leaf(true,false);
#endif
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
#ifdef PROTECTED_Q
        put(ProtectedWait,selected);
#endif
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
    // On matching a pending root to its parent, the mark passes
    // across the matching edge, including on a black-black pair.
    for(dst=0;dst<2;++dst){
        for(const auto& [t,h]:prev[dst][Wait].members)if(recent(h)){
            put(first_closed,combine(top,t));
#ifdef PROTECTED_Q
            put(SpecialPair,combine(selected,t));
#endif
        }
#ifdef PROTECTED_Q
        // The two endpoints cannot both belong to the independent set.
        for(const auto& [t,h]:prev[dst][ProtectedWait].members)if(recent(h))
            put(SpecialPair,combine(top,t));
#elif defined(ONE_Q)
        for(const auto& [t,h]:prev[dst][Seen].members)if(recent(h))
            put(SpecialPair,combine(top,t));
#endif
        for(const auto& [p,h]:part[dst][II].members)if(recent(h))put(G,p.close(b,r,0,4));
        for(const auto& [p,h]:part[dst][I].members)if(recent(h)) {
            put(F,p.close(b,i,0,0));
            put(Z,p.close(b,r,0,4));
        }
        for(const auto& [p,h]:part[dst][V].members)if(recent(h)) {
            auto z=p.close(b,r,0,4);
            put(B,z);
            put(K,z);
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
                    if(recent(max(a.generation,d.generation)) && allowed(a.t,d.t))
                        put(out,combine(a.t,d.t));
            }
        }
        using Rule=array<Single,3>;
        for(auto [l,u,w]:{
            Rule{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
            {Z,B,B},{Z,F,B},{Z,E,B},
            {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
            {H,K,A},{T,G,T},{G,T,E},{G,T,G},{A,E,A},{B,E,B},{F,E,F},{Z,E,Z},
            {K,E,K},{Z,E,K},{G,A,G},{G,B,G},{G,F,G},{G,E,G},
            {A,Black,A},{B,Black,B},{F,Black,F},{Z,Black,Z},{K,Black,K},
            {Z,Black,K},{G,Black,G},{Z,Black,B},
#ifdef ONE_Q
            {A,BarePair,A},
#endif
            {A,SpecialPair,A},{B,SpecialPair,B},{F,SpecialPair,F},{Z,SpecialPair,Z},
            {K,SpecialPair,K},{Z,SpecialPair,K},{G,SpecialPair,G},{Z,SpecialPair,B},
            {Z,White,B},{Z,White,Z},{B,White,B},{G,White,G},
        }) {
            // Two marked roots would give an augmenting path.
            if(q&&rbit)continue;
            dst=q;
            for(const auto& a:prev[q][l].members)for(const auto& d:prev[rbit][u].members)
                if(recent(max(a.generation,d.generation)) && allowed(a.t,d.t)){
                    // A T child added after Q at G must form E.
                    if(occurrences(a.t)&&(l==T||(l==G&&u==T&&w==G)))continue;
                    put(w,combine(a.t,d.t));
                }
        }
        struct Extend {Pair l; Single u; Pair w;};
        for(auto [l,u,w]:{
            Extend{I,Z,I},{I,Z,V},{X,B,X},{J,B,J},{J,A,Y},{Y,A,Y},
            {J,F,J},{II,G,II},{X,E,X},{J,E,J},
            {I,E,I},{I,E,V},{I,Black,I},{I,Black,V},
            {J,Black,J},{X,Black,X},{J,White,Y},{Y,White,Y},
#ifdef ONE_Q
            {I,BarePair,I},{I,BarePair,V},{CW,BarePair,CW},
#endif
            {I,SpecialPair,I},{I,SpecialPair,V},{X,SpecialPair,X},{J,SpecialPair,J},
            {CW,SpecialPair,CW},{CB,SpecialPair,CB},
            {CW,Z,CW},{CW,E,CW},{CB,A,CB},{CB,B,CB},{CB,F,CB},{CB,E,CB}
        }) {
            // Every cycle vertex can be exposed. For pending vertices
            // of fixed child color, process unmarked children first.
            if((q||rbit)&&l>=CW)continue;
            if(q&&!rbit&&(l==I||l==X||(l==J&&w==J)))continue;
            dst=q||rbit;
            for(const auto& a:part[q][l].members)for(const auto& d:prev[rbit][u].members)
                if(recent(max(a.generation,d.generation)) && allowed(a.t,d.t)){
                    if(l==II&&occurrences(a.t))continue;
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
    Stub,Outer,Near,Far,NonBareReg,SafePair,SafeB,SafeW,NC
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
// On the exceptional seven- or nine-cycle cut one edge, leave
// a chosen endpoint empty if needed, and attach the arms in either order.
// Edge index n-1 is the black-black edge. mid is the entry vertex.
Table small(const vector<Choice>& base){
    const int n=static_cast<int>(base.size()), mid=n/2;
    assert(n==7||n==9);
    Table best;best.fill(missing);
#ifdef ONE_Q
    for(const auto& a:base)best.q_used+=occurrences(a);
    assert(best.q_used<=1);
#endif
    for(int cut=0;cut<n;++cut)for(int vacant=0;vacant<(cut==n-1?1:2);++vacant){
        auto nodes=base;
        if(cut!=n-1){
            Choice& p=nodes[cut+vacant];
            p.x=p.y;
            for(int k=0;k<R;++k)p.mix[k]=k<W?both(p.y[k],p.y[k]):p.y[unordered_slot(k)];
        }
        auto link=[&](const Choice& z,const Choice& t,int edge){
             auto y=edge==n-1?z.append(t.x):inner(z,t);round_choice(y,0);
             return y;
        };
        auto addSide=[&](Choice x,int side){
             int start=side==1?cut:(cut+1)%n;
             if(start==mid)return x;
             auto z=nodes[start];
             for(int distance=0;distance<n;++distance){
                 int v=(start-side+n)%n;
                 int e=side==1?v:start;
                 if(v==mid)return link(x,z,e);
                 z=link(nodes[v],z,e);start=v;
             }
             assert(false);
             return x;
        };
        for(int side:{1,-1}){
            auto t=addSide(addSide(nodes[mid],side),-side);
            assert(occurrences(t)==occurrences(best));
            for(int k=0;k<N;++k)best[k]=max(best[k],t.x[k]);
            clip(best);
        }
    }
    return best;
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
        }
        for(const auto& z:cb.members) if(g<0 || z.generation==g-1) {
            put(z.t.x[0]==missing?Bother:Bbare,z.t);
            bool extra=occurrences(z.t)&&z.t.x[2]==missing&&z.t.x[W]==0;
            bool special=(z.t.x[W]==-4||extra)&&z.t.x[1]>=2;
            put(special?Special:Regular,z.t);
            if(!special&&z.t.x[0]==missing)put(NonBareReg,z.t);
        }
        if(g==0)return changed;
    }
    auto recent=[&](int h){return g<0||h==g-1;};
    using List=Family<Choice>;
    auto join=[&](const List& l,const List& r,Path out){
        for(const auto& a:l.members)for(const auto& d:r.members)
            if(recent(max(a.generation,d.generation))&&allowed(a.t,d.t))put(out,inner(a.t,d.t));
    };
    auto connect=[&](const List& l,const List& r,Single out){
        for(const auto& a:l.members)for(const auto& d:r.members)
            if(recent(max(a.generation,d.generation))&&allowed(a.t,d.t))enter(out,inner(a.t,d.t).x);
    };
    // Unrestricted arms. Normal arms have a regular far endpoint.
    join(cw,cb,ChainW);
    join(cw,prev[ChainB],ChainW);
    join(cb,prev[ChainW],ChainB);
    join(cw,prev[Regular],NormalW);
    join(cw,prev[NormalB],NormalW);
    join(cb,prev[NormalW],NormalB);
    connect(prev[NormalW],prev[Regular],White);
    // Recognize all regular arms except Bbare + (Near + Bbare)
    // for a white entry, or Wbare followed by that arm at a black entry.
    join(prev[Far],prev[Regular],SafePair);
    join(prev[Near],prev[NonBareReg],SafePair);
    join(cw,prev[NormalB],SafePair);
    join(prev[Bbare],prev[SafePair],SafeB);
    join(prev[Bother],prev[NormalW],SafeB);
    connect(prev[NormalW],prev[SafeB],White);
    join(cw,prev[Regular],SafeW);
    join(prev[Wother],prev[NormalB],SafeW);
    join(prev[Wbare],prev[SafeB],SafeW);
    connect(prev[NormalB],prev[SafeW],Black);
    // Only Bbare is repeated without making independent choices.
    assert(prev[Bbare].members.size()<=1);
    for(const auto& j:prev[Bbare].members)assert(!occurrences(j.t));
#ifdef ONE_Q
    assert(prev[Wbare].members.size()<=2 && prev[Near].members.size()<=3);
#else
    assert(prev[Wbare].members.size()<=1 && prev[Near].members.size()<=2);
#endif
    const auto& near=prev[Near].members;
    for(auto& j:prev[Bbare].members)for(size_t u=0;u<near.size();++u)
        for(size_t v=u;v<near.size();++v){
            const auto& a=near[u];
            const auto& b=near[v];
            int last=max({j.generation,a.generation,b.generation});
            auto& t=j.t;
            for(auto& w:cw.members)if(recent(max(last,w.generation))&&allowed(a.t,b.t,w.t))
                enter(White,small({t,a.t,t,w.t,t,b.t,t}));
            for(auto& w:prev[Wbare].members)for(auto& x:prev[Wbare].members)
                for(auto& z:cb.members)
                    if(recent(max({last,w.generation,x.generation,z.generation}))
                            && allowed(a.t,b.t,w.t,x.t,z.t))
                        enter(Black,small({t,a.t,t,w.t,z.t,x.t,t,b.t,t}));
        }
    // Keep the black-black edge. Its other endpoint must be empty.
    for(const auto& a:prev[Special].members)for(const auto& d:cb.members)
        if(recent(max(a.generation,d.generation))&&allowed(a.t,d.t))put(Tip,a.t.append(d.t.y));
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
            if(recent(max({a.generation,w.generation,b.generation}))&&allowed(a.t,w.t,b.t)){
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
            if(recent(max({a.generation,w.generation,b.generation}))&&allowed(a.t,w.t,b.t)) {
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
    for(int pass=0;;++pass) {
        assert(pass<80);
        int h=pass?1:0;
        while(outer(h)) {++h;assert(h<160);}
        prepare(single,NS);
        Count fresh=prepare(paired,CW);
        std::cout<<"outer "<<pass<<" generation "<<h<<" new colors "<<fresh<<std::endl;
        if(!fresh)break;
        int g=1;
        while(cycle(g)) {++g;assert(g<160);}
        prepare(paired,NP);
        for(auto& v:path)for(auto& a:v.members)a.generation=-2;
        fresh=prepare(single,White);
        std::cout<<"cycle "<<pass<<" generation "<<g<<" new entries "<<fresh<<std::endl;
        if(!fresh)break;
    }
#ifdef COMPLETE_PAIRS
    audit=true;
#endif
    assert(!outer(-1));
    assert(!cycle(-1));
    std::cout<<"A B Z F K H T E G Wait "
#ifdef PROTECTED_Q
               "ProtectedWait "
#elif defined(ONE_Q)
               "Seen BarePair "
#endif
               "SpecialPair White Black\n";
    for(auto& f:single)sizes(f);
    std::cout<<"I J X Y V II CW CB\n";
    for(auto& f:paired)sizes(f);
    std::cout<<"Wbare Wother Bbare Bother Special Regular ChainW ChainB"
               " NormalW NormalB FreeW FreeB Tip TurnW TurnB One ... Six EndW EndB Stub Outer"
               " Near Far NonBareReg SafePair SafeB SafeW\n";
    sizes(path);
    std::cout<<"products "<<products<<", cycle roots "<<core_roots
             <<", other roots "<<outer_roots<<"\n";
}
