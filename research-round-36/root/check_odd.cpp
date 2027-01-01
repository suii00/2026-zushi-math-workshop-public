// Odd.md. Counts for the first branching vertex of a white-rooted tree.
#include "../../research-round-35/cover/cycle_tables.hpp"

namespace {
// Every score is the total weight minus a multiple of four.
// A sum of two scores need only be congruent to twice the weight mod 4.
void round4(Table& t,int w) {
    for(int k=0;k<N;k++)if(t[k]!=missing) {
        int m=k<W?1:2;
        t[k]+=(m*w-t[k])&3;
    }
}
void round4(Choice& p,int w) {
    round4(p.x,w);
    round4(p.y,w);
    for(int& u:p.mix)if(u!=missing)u+=(2*w-u)&3;
}

using Tables=Family<Table>;
struct Row {
    Tables white,black,other;
    Family<Choice> open;
};


Table join(const Table& a,const Table& b,int s) {
    auto z=combine(a,b);
    round4(z,2*s);
    return z;
}
Choice extend(const Choice& a,const Table& b,int s) {
    auto z=a.append(b);
    round_choice(z,1);
    round4(z,2*s+1);
    return z;
}
Table close_black(const Choice& p,int s) {
    auto z=p.close(leaf(false,false),leaf(true,false),0,4);
    round4(z,2*s);
    return z;
}
Table one_white() {
    Table t=leaf(true,true);
    for(int k=0;k<N;k++)if(t[k]!=missing)t[k]-=k<W?1:2;
    return t;
}
Choice pending() {
    return Choice(leaf(true,true),leaf(false,false));
}


// Q counts unmatched white children added to a black vertex.
// L and L+1 represent all larger sizes of the same parity.
#ifdef SUBDIVISION_ONLY
constexpr int L=16,Q=0;
#else
constexpr int L=12,Q=2;
#endif
using Grid=array<array<Row,L+2>,Q+1>;
int bin(int k) {
    assert(0<=k && k<=2*(L+1));
    return k<L?k:L+k%2;
}

void build(Grid& rows) {
    Count products=0;
    auto step=[&](int g) {
        bool change=false;
        auto save=[&](auto& f,const auto& t) {
            if(g<0)add_count(products);
            change|=f.store(t,g);
        };
        if(g<=0) {
            save(rows[0][0].open,pending());
            save(rows[0][0].white,one_white());
            if(!g)return change;
        }
        const auto prev=rows;
        for(int q=0;q<=Q;q++)for(int a=0;a<L+2;a++) {
            const auto& l=prev[q][a];
            for(const auto& p:l.open.members)if(g<0||p.generation+1==g)
                save(rows[q][bin(a+1)].black,close_black(p.t,a+1));
            for(int u=0;u<=Q-q;u++)for(int b=0;b<L+2;b++) {
                int s=bin(a+b),v=q+u;
                const auto& r=prev[u][b];
                auto& z=rows[v][s];
                auto once=[&](const auto& i,const auto& j) {
                    return g<0||max(i.generation,j.generation)+1==g;
                };
                for(const auto& y:r.black.members) {
                    for(const auto& x:l.open.members)if(once(x,y))
                        save(z.open,extend(x.t,y.t,s));
                    for(const auto& x:l.white.members)if(once(x,y)) {
                        save(z.white,join(x.t,y.t,s));
                        if(v<Q) {
                            auto t=join(y.t,x.t,s);
                            save(rows[v+1][s].black,t);
                            save(rows[v+1][s].other,t);
                        }
                    }
                    for(const auto& x:l.other.members)if(once(x,y))
                        save(z.black,join(y.t,x.t,s));
                }
            }
        }
        return change;
    };
    int g=0;
    while(step(g))assert(++g<60);
#ifdef FULL_ODD
    audit=true;
#endif
    assert(!step(-1));
    cout<<"generation "<<g<<" products "<<products<<endl;
}

#ifndef SUBDIVISION_ONLY
// Upper bounds forced by F=alpha-ceil(a/2), M=alpha-1-floor(a/2).
// An open white root carries one extra unit.
bool fits(const Table& t,int a,int extra=0) {
    int d=(a&1)?-2:0;
    return t[1]<=d+extra && t[2]<=-4-d+extra && t[W]<=-4+2*extra;
}
bool possible(const Table& z,int a) {
    assert(a>=13 && a%2==1);
    return fits(join(one_white(),z,a),a);
}

void first(const Grid& r) {
    Count single=0,black=0;
    for(int q=0;q<=Q;q++) {
        for(const auto& x:r[q][L].open.members) {
            assert(!possible(close_black(x.t,L+1),L+1));
            add_count(single);
        }
        for(int u=1;u+q<=Q;u++)for(int a=1;a<=L+1;a++)
            for(int b=1;b<=L+1;b++)if(bin(a+b)==L+1)
                for(const auto& x:r[q][a].black.members)
                    for(const auto& y:r[u][b].other.members) {
                        assert(!possible(join(x.t,y.t,a+b),a+b));
                        add_count(black);
                    }
    }
    assert(single&&black);
    cout<<"one white child alone "<<single<<" last black child "<<black<<endl;
}

void two(const Grid& r) {
    Count pairs=0,remain=0;
    for(int q:{0,1})for(int a=1;a<=L+1;a++)for(int b=1;b<=L+1;b++) {
        if((a+b)%2||a+b<12)continue;
        for(const auto& u:r[0][a].open.members)for(const auto& v:r[q][b].white.members) {
            add_count(pairs);
            if(!fits(u.t.x,a,1)||!fits(v.t,b))continue;
            if(!possible(join(close_black(u.t,a+1),v.t,a+b+1),a+b+1))continue;
            add_count(remain);
            cout<<"two "<<q<<" "<<a<<" "<<b<<'\n';
            assert(a==4 || a==6 || (q==1 && a==2 && b>=10));
        }
    }
    assert(pairs&&remain);
    cout<<"pairs "<<pairs<<" remaining "<<remain<<endl;
}

// A final split detects all white roots with at least two black children.
void nonleaf(const Grid& r) {
    Count small=0,large=0,eligible=0;
    for(int k:{4,6})for(int a=1;a<k;a++) {
        for(const auto& x:r[0][a].white.members)
            for(const auto& y:r[0][k-a].black.members) {
                add_count(small);
                assert(!fits(join(x.t,y.t,k),k));
            }
    }
    for(const auto& u:r[0][2].open.members)if(fits(u.t.x,2,1)) {
        auto g=close_black(u.t,3);
        for(int q:{0,1})for(int a=1;a<=L+1;a++)for(int b=1;b<=L+1;b++) {
            if((a+b)%2 || a+b<10)continue;
            for(const auto& x:r[q][a].white.members)
                for(const auto& y:r[1-q][b].black.members) {
                    add_count(large);
                    auto v=join(x.t,y.t,a+b);
                    if(!fits(v,a+b))continue;
                    add_count(eligible);
                    assert(!possible(join(g,v,a+b+3),a+b+3));
                }
        }
    }
    assert(small&&large&&eligible);
    cout<<"nonleaf "<<small<<" "<<large<<" eligible "<<eligible<<endl;
}

void three(const Grid& r) {
    Count triples=0,left=0;
    for(int a=1;a<=L+1;a++)for(int b=a;b<=L+1;b++)for(int c=b;c<=L+1;c++) {
        if((a+b+c)%2 || a+b+c<12)continue;
        for(const auto& u:r[0][a].open.members)
            for(const auto& v:r[0][b].white.members) {
                auto g=join(close_black(u.t,a+1),v.t,a+b+1);
                for(const auto& w:r[0][c].white.members) {
                    add_count(triples);
                    if(!possible(join(g,w.t,a+b+c+1),a+b+c+1))continue;
                    assert(a==4&&b==4&&c==4);
                    add_count(left);
                }
            }
    }
    assert(triples&&left);
    cout<<"triples "<<triples<<" remaining "<<left<<endl;
}
#endif
} // namespace

#ifndef SUBDIVISION_ONLY
int main() {
    initialize_tables();
    assert((slots[0]==pair{1,2}));
    Grid r;
    build(r);
    first(r);
    two(r);
    nonleaf(r);
    three(r);
}
#endif
