// OnePair.md. One extra matching edge outside the white set, arbitrary root.
#include "cycle_tables.hpp"

namespace {
enum Single {A,B,Z,F,K,H,T,E,G,Wait,Seen,BarePair,SpecialPair,NS};
enum Pair {I,J,X,Y,V,II,NP};
array<array<Family<Table>,NS>,2> single;
array<array<Family<Choice>,NP>,2> paired;
Count products=0, outer_roots=0;

void root(const Table& t,Count& count,int g) {
    assert(words[1]=="D" && words[2]=="U" && slots[0]==make_pair(1,2));
    assert(t[W]>=-4);
    if(g<0)add_count(count);
}

// A mark records the occurrence of the exceptional pair.
// A weaker table may forget a mark, but may not introduce one.
template<class Array,class Item>
bool offer(Array& f,int marked,int type,const Item& item,int g){
    if(marked)for(auto& a:f[0][type].members)if(weak(a.t,item))return false;
    if(!f[marked][type].store(item,g))return false;
    if(!marked)erase_if(f[1][type].members,[&](const auto&e){return weak(item,e.t);});
    return true;
}
bool outer(int g) {
    const Table i=leaf(true,true), b=leaf(false,false), r=leaf(true,false);
    Table bare;
    bare.fill(missing);
    bare[0]=bare[3]=-2;
    bare[1]=2;
    clip(bare);
    const auto prev=single;
    const auto part=paired;
    bool changed=false;
    int dst=0;
    auto put=[&](Single c, Table t) {
        round_table(t,0);
        if(g<0)add_count(products);
        if (c==A || c==B || c==F || c==E || c==T || c==SpecialPair) root(t,outer_roots,g);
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
        put(Wait,bare);
        dst=0;
        for(Pair c:{I,II,X})choose(c,Choice(i,b));
        choose(J,Choice(r,b));
        if(g==0)return changed;
    }
    auto recent=[&](int h){return g<0||h==g-1;};
    for(dst=0;dst<2;++dst){
        for(const auto& [t,h]:prev[dst][Wait].members)if(recent(h))put(BarePair,combine(bare,t));
        for(const auto& [t,h]:prev[dst][Seen].members)if(recent(h))put(SpecialPair,combine(bare,t));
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
        if(q&&rbit)continue;
        dst=q||rbit;
        // Each endpoint can receive any ordinary branch.
        // Seen and SpecialPair have a white child at one of the endpoints.
        if(q)for(Single c:{A,B,F,E}){
            for(Single l:{Wait,Seen,BarePair,SpecialPair}){
                Single w=l;
                if(c==A)w=(l==Wait||l==Seen)?Seen:SpecialPair;
                for(const auto& a:prev[q][l].members)for(const auto& d:prev[0][c].members)
                    if(recent(max(a.generation,d.generation)))put(w,combine(a.t,d.t));
            }
        }
        using Rule=array<Single,3>;
        for(auto [l,u,w]:{
            Rule{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
            {Z,B,B},{Z,F,B},{Z,E,B},
            {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
            {H,K,A},{T,G,T},{G,T,E},{G,T,G},{A,E,A},{B,E,B},{F,E,F},{Z,E,Z},
            {K,E,K},{Z,E,K},{G,A,G},{G,B,G},{G,F,G},{G,E,G},
            {A,BarePair,A},{A,SpecialPair,A},{B,SpecialPair,B},{F,SpecialPair,F},{Z,SpecialPair,Z},
            {K,SpecialPair,K},{Z,SpecialPair,K},{G,SpecialPair,G},{Z,SpecialPair,B},
        }) {
            // A marked child at T goes last. At a marked G the only
            // remaining T child allowed is the last one forming E.
            if(q&&(l==T||(l==G&&u==T&&w==G)))continue;
            for(const auto& a:prev[q][l].members)for(const auto& d:prev[rbit][u].members)
                if(recent(max(a.generation,d.generation)))put(w,combine(a.t,d.t));
        }
        struct Extend {Pair l; Single u; Pair w;};
        for(auto [l,u,w]:{
            Extend{I,Z,I},{I,Z,V},{X,B,X},{J,B,J},{J,A,Y},{Y,A,Y},
            {J,F,J},{II,G,II},{X,E,X},{J,E,J},
            {I,E,I},{I,E,V},
            {I,BarePair,I},{I,BarePair,V},{I,SpecialPair,I},{I,SpecialPair,V},{X,SpecialPair,X},{J,SpecialPair,J},
        }) {
            // A marked child of one color is last among that color.
            if(q&&(l==II||l==I||l==X||(l==J&&w==J)))continue;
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
    int h=0;
    while(outer(h)){++h;assert(h<120);}
#ifdef COMPLETE_PAIRS
    audit=true;
#endif
    assert(!outer(-1));
    std::cout<<"fixed "<<h<<"\n";
    std::cout<<"A B Z F K H T E G Wait Seen BarePair SpecialPair\n";
    for(auto& f:single)sizes(f);
    std::cout<<"I J X Y V II\n";
    for(auto& f:paired)sizes(f);
    std::cout<<"products "<<products<<", roots "<<outer_roots<<"\n";
}
