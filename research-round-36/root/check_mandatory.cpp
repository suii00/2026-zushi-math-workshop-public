// Mandatory.md. One unmatched white vertex. All pairs meet the white set.
#define SUBDIVISION_ONLY
#include "check_odd.cpp"

namespace {
enum Single {A,B,Z,F,K,H,T,E,G,NS};
enum Pair {I,J,X,Y,V,II,NP};
struct Profile {
    array<Family<Table>,NS> full;
    array<Family<Choice>,NP> part;
};
constexpr int cut=4;
int index_of(int a) {
    assert(a>=0 && a<=2*(cut+1));
    return a<cut?a:cut+a%2;
}
// q unmatched white, h presence of an ordinary pair, a completed pairs.
using Data=array<array<array<Profile,cut+2>,2>,2>;
Data profiles;
Count products=0,roots=0,leftA=0,leftT=0;

bool improved(const Table& t) {
    array<int,W> bonus{};
    for(int j=0;j<W;++j) {
        for(char c:words[j])
            bonus[j]+=4*((c=='U')-(c=='C'||c=='L'));
        if(t[j]!=missing && t[j]+bonus[j]>2)return true;
    }
    for(int j=W;j<N;++j) {
        auto [a,b]=slots[j-W];
        if(t[j]!=missing && t[j]+bonus[a]+bonus[b]>4)return true;
    }
    return false;
}

enum Last {Other,CloseY,FirstG};
bool step(int g) {
    const auto prev=profiles;
    bool change=false;
    const auto i=leaf(true,true),r=leaf(true,false),b=leaf(false,false);
    auto put=[&](int q,int h,int k,Single kind,Table z,Last last=Other) {
        round4(z,2*k);
        if(g<0) {
            add_count(products);
            if(h && q && k==cut+1 && (kind==A||kind==B||kind==F||kind==E||kind==T)) {
                add_count(roots);
                if(!improved(z)) {
                    if(kind==A) {
                        assert(last==CloseY && z[W]>=0);
                        add_count(leftA);
                    } else {
                        assert(kind==T && last==FirstG);
                        add_count(leftT);
                    }
                }
            }
        }
        change|=profiles[q][h][k].full[kind].store(z,g);
    };
    auto prep=[&](int q,int h,int k,Pair kind,Choice z) {
        round_choice(z,1);
        round4(z,2*k+1);
        if(g<0)add_count(products);
        change|=profiles[q][h][k].part[kind].store(z,g);
    };
    if(g<=0) {
        put(1,0,0,T,one_white());
        put(0,1,2,A,square());
        for(Pair c:{I,II,X})prep(0,c!=II,0,c,Choice(i,b));
        prep(0,1,0,J,Choice(r,b));
        if(!g)return change;
    }
    auto recent=[&](int h){return g<0||h==g-1;};
    for(int q=0;q<=1;q++)for(int h=0;h<=1;h++)for(int a=0;a<=cut+1;a++) {
        const auto& f=prev[q][h][a];
        int k=index_of(a+1);
        for(const auto& x:f.part[II].members)if(recent(x.generation))
            put(q,h,k,G,x.t.close(b,r,0,4));
        for(const auto& x:f.part[I].members)if(recent(x.generation)) {
            put(q,h,k,F,x.t.close(b,i,0,0));
            put(q,h,k,Z,x.t.close(b,r,0,4));
        }
        for(const auto& x:f.part[V].members)if(recent(x.generation)) {
            auto z=x.t.close(b,r,0,4);
            put(q,h,k,B,z);
            put(q,h,k,K,z);
        }
        for(const auto& x:f.part[J].members)if(recent(x.generation))
            put(q,h,k,H,x.t.close(b,i,4,0));
        for(const auto& x:f.part[X].members)if(recent(x.generation))
            put(q,h,k,A,x.t.close(b,i,0,0));
        for(const auto& x:f.part[Y].members)if(recent(x.generation))
            put(q,h,k,A,x.t.close(b,i,4,0),CloseY);
        for(int m=0;m+q<=1;m++)for(int v=0;v<=1;v++)for(int a2=0;a2<=cut+1;a2++) {
            const auto& o=prev[m][v][a2];
            int c=index_of(a+a2);
            using Rule=array<Single,3>;
            for(auto [l,u,w]:{
                Rule{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
                {Z,B,B},{Z,F,B},{Z,E,B},
                {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
                {H,K,A},{T,G,T},{G,T,E},{A,E,A},{B,E,B},{F,E,F},{Z,E,Z},
                {K,E,K},{Z,E,K},{G,A,G},{G,B,G},{G,F,G}}) {
                Last last=(l==T && u==G && a==0)?FirstG:Other;
                for(const auto& x:f.full[l].members)for(const auto& y:o.full[u].members)
                    if(recent(max(x.generation,y.generation)))
                        put(q+m,h|v,c,w,combine(x.t,y.t),last);
            }
            struct Ext {Pair l; Single u; Pair w;};
            for(auto [l,u,w]:{Ext{I,Z,I},{I,Z,V},{X,B,X},{J,B,J},{J,A,Y},{Y,A,Y},
                {J,F,J},{II,G,II},{X,E,X},{J,E,J},{I,E,I},{I,E,V}}) {
                for(const auto& x:f.part[l].members)for(const auto& y:o.full[u].members)
                    if(recent(max(x.generation,y.generation)))
                        prep(q+m,h|v,c,w,x.t.append(y.t));
            }
        }
    }
    return change;
}
} // namespace

int main() {
    initialize_tables();
    assert((slots[0]==pair{1,2}) && words[1]=="D" && words[2]=="U");
    int gen=0;
    while(step(gen))assert(++gen<100);
#ifdef FULL_ODD
    audit=true;
#endif
    assert(!step(-1));
    cout<<"generation "<<gen<<" products "<<products<<" roots "<<roots<<endl;
    cout<<"left A "<<leftA<<" T "<<leftT<<endl;
}
