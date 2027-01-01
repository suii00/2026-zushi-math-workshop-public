// EqualGap.md. Odd cycles with a single black-black edge, arbitrary root.
#include "cycle_tables.hpp"

namespace {
enum Single {A,B,Z,F,K,H,T,E,G,White,Black,NS};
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
    const auto prev=single;
    const auto part=paired;
    bool changed=false;
    int dst=0;
    auto put=[&](Single c, Table t) {
        round_table(t,0);
        if(g<0)add_count(products);
        if (c==A || c==B || c==F || c==E || c==T) root(t,outer_roots,g);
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
    // across the matching edge.
    for(dst=0;dst<2;++dst){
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
        using Rule=array<Single,3>;
        for(auto [l,u,w]:{
            Rule{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
            {Z,B,B},{Z,F,B},{Z,E,B},
            {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
            {H,K,A},{T,G,T},{G,T,E},{G,T,G},{A,E,A},{B,E,B},{F,E,F},{Z,E,Z},
            {K,E,K},{Z,E,K},{G,A,G},{G,B,G},{G,F,G},{G,E,G},
            {A,Black,A},{B,Black,B},{F,Black,F},{Z,Black,Z},{K,Black,K},
            {Z,Black,K},{G,Black,G},{Z,Black,B},
            {Z,White,B},{Z,White,Z},{B,White,B},{G,White,G},
        }) {
            // Two marked roots would give an augmenting path.
            if(q&&rbit)continue;
            dst=q;
            for(const auto& a:prev[q][l].members)for(const auto& d:prev[rbit][u].members)
                if(recent(max(a.generation,d.generation)))put(w,combine(a.t,d.t));
        }
        struct Extend {Pair l; Single u; Pair w;};
        for(auto [l,u,w]:{
            Extend{I,Z,I},{I,Z,V},{X,B,X},{J,B,J},{J,A,Y},{Y,A,Y},
            {J,F,J},{II,G,II},{X,E,X},{J,E,J},
            {I,E,I},{I,E,V},{I,Black,I},{I,Black,V},
            {J,Black,J},{X,Black,X},{J,White,Y},{Y,White,Y},
            {CW,Z,CW},{CW,E,CW},{CB,A,CB},{CB,B,CB},{CB,F,CB},{CB,E,CB}
        }) {
            // Every cycle vertex can be exposed. For pending vertices
            // of fixed child color, process unmarked children first.
            if((q||rbit)&&l>=CW)continue;
            if(q&&!rbit&&(l==I||l==X||(l==J&&w==J)))continue;
            dst=q||rbit;
            for(const auto& a:part[q][l].members)for(const auto& d:prev[rbit][u].members)
                if(recent(max(a.generation,d.generation)))choose(w,a.t.append(d.t));
        }
    }
    return changed;
}

enum Path {
    Wbare,Wother,Bbare,Bother,Special,Regular,
    ChainW,ChainB,NormalW,NormalB,FreeW,FreeB,Tip,TurnW,TurnB,
    One,Two,Three,Four,Five,Six,EndW,EndB,
    Stub,Outer,NC
};
array<Family<Choice>,NC> path;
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
        }
        for(const auto& z:cb.members) if(g<0 || z.generation==g-1) {
            put(z.t.x[0]==missing?Bother:Bbare,z.t);
            put(z.t.x[W]==-4 && z.t.x[1]>=2?Special:Regular,z.t);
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
    join(cb,prev[NormalW],NormalB);
    connect(prev[NormalW],prev[Regular],White);
    connect(prev[NormalW],prev[NormalB],White);
    connect(prev[NormalB],prev[NormalW],Black);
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
    std::cout<<"A B Z F K H T E G White Black\n";
    for(auto& f:single)sizes(f);
    std::cout<<"I J X Y V II CW CB\n";
    for(auto& f:paired)sizes(f);
    std::cout<<"Wbare Wother Bbare Bother Special Regular ChainW ChainB"
               " NormalW NormalB FreeW FreeB Tip TurnW TurnB One ... Six EndW EndB Stub Outer\n";
    sizes(path);
    std::cout<<"products "<<products<<", cycle roots "<<core_roots
             <<", other roots "<<outer_roots<<"\n";
}
