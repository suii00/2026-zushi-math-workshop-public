// OneCycleAll.md. A single unbalanced cycle, arbitrary position of the root.
#include "cycle_tables.hpp"

namespace {
enum Single {A,B,Z,F,K,H,T,E,G,Black,NS};
enum Pair {I,J,X,Y,V,II,CW,CB,NP};
array<array<Family<Table>,NS>,2> single;
array<array<Family<Choice>,NP>,2> paired;
Count products=0, outer_roots=0, core_roots=0;

void root(const Table& t,Count& count,int g) {
    assert(words[1]=="D" && words[2]=="U" && slots[0]==make_pair(1,2));
    assert(t[W]>=-4);
    if(g<0)add_count(count);
}

// m counts the number of distinguished odd cycles.
bool outer(int m,int g) {
    const Table i=leaf(true,true), b=leaf(false,false), r=leaf(true,false);
    const auto prev=single;
    const auto part=paired;
    bool changed=false;
    auto put=[&](Single c, Table t) {
        round_table(t,0);
        if(g<0)add_count(products);
        if (m && (c==A || c==B || c==F || c==T || c==E)) root(t,outer_roots,g);
        changed|=single[m][c].store(t,g);
    };
    auto choose=[&](Pair c,Choice p) {
        round_choice(p,c<CW);
        if(g<0)add_count(products);
        changed|=paired[m][c].store(p,g);
    };
    // Only the unmarked phase contains initial vertices.
    if(!m && g<=0) {
        Table t=i;
        for(int k=0;k<N;++k)if(t[k]!=missing)t[k]-=k<W?1:2;
        put(T,t);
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
    for(const auto& [p,h]:part[m][II].members)if(recent(h))put(G,p.close(b,r,0,4));
    for(const auto& [p,h]:part[m][I].members)if(recent(h)) {
        put(F,p.close(b,i,0,0));
        put(Z,p.close(b,r,0,4));
    }
    for(const auto& [p,h]:part[m][V].members)if(recent(h)) {
        auto z=p.close(b,r,0,4);
        put(B,z);
        put(K,z);
    }
    for(const auto& [p,h]:part[m][J].members)if(recent(h))put(H,p.close(b,i,4,0));
    for(const auto& [p,h]:part[m][X].members)if(recent(h))put(A,p.close(b,i,0,0));
    for(const auto& [p,h]:part[m][Y].members)if(recent(h))put(A,p.close(b,i,4,0));
    for(int q=0;q<=m;++q) {
        using Rule=array<Single,3>;
        for(auto [l,u,w]:{
            Rule{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
            {Z,B,B},{Z,F,B},{Z,E,B},{Z,Black,B},
            {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
            {H,K,A},{T,G,T},{G,T,E},{G,T,G},{A,E,A},{B,E,B},{F,E,F},{Z,E,Z},
            {K,E,K},{Z,E,K},{G,A,G},{G,B,G},{G,F,G},{G,E,G},
            {A,Black,A},{B,Black,B},{F,Black,F},{Z,Black,Z},{K,Black,K},
            {Z,Black,K},{G,Black,G}
        }) {
            // Attach the distinguished child last at T, and before
            // the final unmarked T (if any) at a root of type G.
            if(q && (l==T || (l==G && u==T && w==G)))continue;
            for(const auto& a:prev[q][l].members)for(const auto& d:prev[m-q][u].members)
                if(recent(max(a.generation,d.generation)))put(w,combine(a.t,d.t));
        }
        struct Extend {Pair l; Single u; Pair w;};
        for(auto [l,u,w]:{
            Extend{I,Z,I},{I,Z,V},{V,Z,V},{X,B,X},{J,B,J},{J,A,Y},{Y,A,Y},{Y,B,Y},
            {J,F,J},{Y,F,Y},{II,G,II},{X,E,X},{Y,E,Y},{J,E,J},
            {I,E,I},{V,E,V},{I,E,V},{I,Black,I},{I,Black,V},{V,Black,V},
            {J,Black,J},{Y,Black,Y},{X,Black,X},
            {CW,Z,CW},{CW,E,CW},{CB,A,CB},{CB,B,CB},{CB,F,CB},{CB,E,CB}
        }) {
            if((q && l==II) || (m && l>=CW))continue;
            for(const auto& a:part[q][l].members)for(const auto& d:prev[m-q][u].members)
                if(recent(max(a.generation,d.generation)))choose(w,a.t.append(d.t));
        }
    }
    return changed;
}

enum Path {
    Wbare,Wother,Bbare,Bother,Special,Regular,
    ChainW,ChainB,NormalW,NormalB,FreeW,FreeB,Tip,TurnW,TurnB,
    One,Two,Three,Four,Five,Six,Seven,Eight,EndW,EndB,
    NC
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
    if(g<=0) {
        for(const auto& z:cw.members) {
            put(z.t.x[0]==missing?Wother:Wbare,z.t);
            put(FreeW,z.t);
        }
        for(const auto& z:cb.members) {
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
    connect(prev[NormalW],prev[Regular],A);
    connect(prev[NormalW],prev[NormalB],A);
    connect(prev[NormalB],prev[NormalW],Black);
    // Keep the black-black edge. Its other endpoint must be empty.
    for(const auto& a:prev[Special].members)for(const auto& d:cb.members)
        if(recent(max(a.generation,d.generation)))put(Tip,a.t.append(d.t.y));
    join(cb,prev[FreeW],FreeB);
    join(cw,prev[FreeB],FreeW);
    join(cw,prev[Tip],TurnW);
    join(cw,prev[TurnB],TurnW);
    join(cb,prev[TurnW],TurnB);
    connect(prev[FreeW],prev[Tip],A);
    connect(prev[FreeW],prev[TurnB],A);
    connect(prev[TurnB],prev[FreeW],Black);
    // The entry is an endpoint. Inspect a prefix of up to five vertices.
    connect(prev[Bother],prev[ChainW],Black);
    join(prev[Wother],cb,One);
    join(prev[Wother],prev[ChainB],One);
    connect(prev[Bbare],prev[One],Black);
    join(prev[Bother],prev[ChainW],Two);
    for(Path c:{Bother,Two})join(prev[Wbare],prev[c],Three);
    connect(prev[Bbare],prev[Three],Black);
    join(prev[Wbare],prev[Bbare],Four);
    connect(prev[Bbare],prev[Four],Black);
    join(prev[Bbare],prev[One],Five);
    join(prev[Wbare],prev[Five],Six);
    connect(prev[Bbare],prev[Six],Black);
    join(prev[Bbare],prev[Three],Seven);
    join(prev[Wbare],prev[Seven],Eight);
    connect(prev[Bbare],prev[Eight],Black);
    // Five bare representatives. Leave the white neighbor empty.
    join(prev[Bbare],prev[Four],EndB);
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
template<class Set>void earlier(Set& a){
    for(auto& f:a)for(auto& v:f.members)v.generation= -2;
}
template<class Set>void sizes(const Set& a){
    for(size_t k=0;k<a.size();++k)std::cout<<(k?" ":"")<<a[k].members.size();
    std::cout<<"\n";
}
}  // namespace

int main() {
    initialize_tables();
    auto run=[](auto step,int start){
        int g=start;
        while(step(g)){++g;assert(g<160);}
        std::cout<<"generation "<<g<<std::endl;
#ifdef COMPLETE_PAIRS
        audit=true;
#endif
        assert(!step(-1));
        audit=false;
    };
    run([](int g){return outer(0,g);},0);
    std::cout<<"plain A B Z F K H T E G Black\n";
    sizes(single[0]);
    std::cout<<"plain I J X Y V II CW CB\n";
    sizes(paired[0]);
    earlier(single[0]);earlier(paired[0]);
    // The two base colors participate in the seed joins of the next phase.
    for(Pair c:{CW,CB})for(auto& v:paired[0][c].members)v.generation=0;
    run(cycle,0);
    std::cout<<"path Wbare Wother Bbare Bother Special Regular ChainW ChainB"
               " NormalW NormalB FreeW FreeB Tip TurnW TurnB One ... Eight EndW EndB\n";
    sizes(path);
    earlier(paired[0]);
    for(auto& f:single[1])for(auto& v:f.members)v.generation=0;
    run([](int g){return outer(1,g);},1);
    std::cout<<"marked A B Z F K H T E G Black\n";
    sizes(single[1]);
    std::cout<<"marked I J X Y V II CW CB\n";
    sizes(paired[1]);
    std::cout<<"products "<<products<<", cycle roots "<<core_roots
             <<", other roots "<<outer_roots<<"\n";
}
