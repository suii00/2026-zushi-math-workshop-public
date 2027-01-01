// OneCycle.md. The root belongs to the cycle or reaches it through T and S.
#include "cycle_tables.hpp"

namespace {
enum Single {A,B,Z,F,K,H,T,E,G,Odd,TM,EM,GM,NS};
enum Pair {I,J,X,Y,V,II,IIM,CW,CB,ChainW,ChainB,NP};
array<Family<Table>,NS> single;
array<Family<Choice>,NP> paired;
Count products=0, t_roots=0, white_roots=0, singles=0;

// Normal return is only possible after every final rule has a witness.
bool step(int g) {
    const Table i=leaf(true,true), b=leaf(false,false), r=leaf(true,false);
    const auto prev=single;
    const auto part=paired;
    bool changed=false;
    auto root=[&](const Table& t,Count& count) {
        assert(t[1]>=0 || t[2]>=-4 || t[W]>=-4);
        if (g<0) {
            add_count(count);
            if (t[W]<-4) add_count(singles);
        }
    };
    auto put=[&](Single kind,Table z) {
        round_table(z,0);
        if (g<0) add_count(products);
        if (kind==TM) {
            assert(z[W]>=-4);
            root(z,t_roots);
        }
        changed|=single[kind].store(z,g);
    };
    auto choose=[&](Pair kind,Choice z) {
        round_choice(z,kind<CW);
        if (g<0) add_count(products);
        changed|=paired[kind].store(z,g);
    };
    if (g<=0) {
        Table t=i;
        for (int k=0;k<N;++k) if (t[k]!=missing) t[k]-=k<W?1:2;
        put(T,t);
        put(A,square());
        for (Pair h:{I,II,X}) choose(h,Choice(i,b));
        choose(J,Choice(r,b));
        Table wx,we,bx,be;
        for (Table* a:{&wx,&we,&bx,&be}) a->fill(missing);
        wx[0]=wx[3]=2;
        wx[1]=we[1]=-2;
        bx[0]=bx[3]=bx[1]=be[1]=0;
        choose(CW,Choice(wx,we));
        choose(CB,Choice(bx,be));
        if (g==0) return changed;
    }
    auto recent=[&](int h) {return g<0 || h==g-1;};

    // Ordinary pairs and the strict T,S forest.
    for (Pair c:{II,IIM}) for (const auto& [p,h]:part[c].members)
        if (recent(h)) put(c==II?G:GM,p.close(b,r,0,4));
    for (const auto& [p,h]:part[I].members) if (recent(h)) {
        put(F,p.close(b,i,0,0));
        put(Z,p.close(b,r,0,4));
    }
    for (const auto& [p,h]:part[V].members) if (recent(h)) {
        auto z=p.close(b,r,0,4);
        put(B,z);
        put(K,z);
    }
    for (const auto& [p,h]:part[J].members) if (recent(h)) put(H,p.close(b,i,4,0));
    for (const auto& [p,h]:part[X].members) if (recent(h)) put(A,p.close(b,i,0,0));
    for (const auto& [p,h]:part[Y].members) if (recent(h)) put(A,p.close(b,i,4,0));

    using Rule=array<Single,3>;
    for (auto [l,u,w]:{
        Rule{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
        {Z,B,B},{Z,F,B},{Z,E,B},
        {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
        {H,K,A},{T,G,T},{G,T,E},{G,T,G},{A,E,A},{B,E,B},{F,E,F},{Z,E,Z},
        {K,E,K},{Z,E,K},{G,A,G},{G,B,G},{G,F,G},{G,E,G},
        // Rules with one distinguished child containing the odd cycle.
        {G,Odd,GM},{T,GM,TM},{G,TM,GM},{G,TM,EM},{GM,T,EM},{G,EM,GM},
        {GM,A,GM},{GM,B,GM},{GM,F,GM},{GM,E,GM}
    }) for (const auto& a:prev[l].members) for (const auto& d:prev[u].members)
        if (recent(max(a.generation,d.generation))) put(w,combine(a.t,d.t));

    struct Extend {Pair l; Single u; Pair w;};
    for (auto [l,u,w]:{
        Extend{I,Z,I},{I,Z,V},{V,Z,V},{X,B,X},{J,B,J},{J,A,Y},{Y,A,Y},{Y,B,Y},
        {J,F,J},{Y,F,Y},{II,G,II},{X,E,X},{Y,E,Y},{J,E,J},
        {I,E,I},{V,E,V},{I,E,V},{II,GM,IIM},
        {CW,Z,CW},{CW,E,CW},{CB,A,CB},{CB,B,CB},{CB,F,CB},{CB,E,CB}
    }) for (const auto& a:part[l].members) for (const auto& d:prev[u].members)
        if (recent(max(a.generation,d.generation))) choose(w,a.t.append(d.t));

    // One alternating path cut at the unique black-black cycle edge.
    // A black entry has one or two arms, a white entry always has two.
    auto enter=[&](Table z,bool white) {
        lift(z);
        if (white) root(z,white_roots);
        put(Odd,z);
    };
    using Path=array<Pair,3>;
    for (auto [l,u,w]:{
        Path{CW,CB,ChainW},{CW,ChainB,ChainW},{CB,ChainW,ChainB},
        {ChainW,CB,CW},{ChainW,ChainB,CW},{ChainB,ChainW,CB}
    }) for (const auto& a:part[l].members) for (const auto& d:part[u].members)
        if (recent(max(a.generation,d.generation))) {
            Choice z=inner(a.t,d.t);
            round_choice(z,0);
            if (w==ChainW || w==ChainB) choose(w,z);
            if (w!=ChainW) enter(z.x,w==CW);
        }
    return changed;
}
}  // namespace

int main() {
    initialize_tables();
    int g=0;
    while (step(g)) {
        ++g;
        assert(g<160);
    }
#ifdef COMPLETE_PAIRS
    audit=true;
#endif
    assert(!step(-1));
    std::cout<<"generation "<<g<<"\nA B Z F K H T E G Odd TM EM GM\n";
    for (int h=0; h<NS; ++h) std::cout<<(h?" ":"")<<single[h].members.size();
    std::cout<<"\nI J X Y V II IIM CW CB ChainW ChainB\n";
    for (int h=0; h<NP; ++h) std::cout<<(h?" ":"")<<paired[h].members.size();
    std::cout<<"\nproducts "<<products<<", T roots "<<t_roots
             <<", white cycle roots "<<white_roots<<", single-word only "<<singles<<"\n";
}
