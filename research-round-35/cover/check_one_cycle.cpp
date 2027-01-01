// OneCycle.md. Score tables and pairs follow research-round-32/matching/check_general.cpp.
// The shared header also checks the synchronization count and supplies REVERSE_RULES.
#include "../counter/words.hpp"
#include <map>

namespace {
constexpr int N=38, missing=-1000000, cap=4;
using Double = array<int,5>;  // output, A1,A2, B1,B2
vector<Double> double_rules;
bool audit=false;
// Direct check with the ordered product of all synchronization rules.
// The fast search uses indexed sublists, the optional audit does not.
vector<array<int,5>> ordered;
constexpr int R=2*N-W;
array<pair<int,int>,R> indices;
int ord[W][W];
int unordered_slot(int k) { return k<N?k:k-N+W; }
int both(int a, int b) { return a==missing || b==missing?missing:a+b; }
const array<pair<int,int>,N-W> slots = {{
    {1,2}, {1,6}, {1,7}, {1,8}, {1,14}, {1,16}, {2,4},
    {2,5}, {2,6}, {2,8}, {2,9}, {3,4}, {4,7}, {13,14},
    {2,13}, {4,14}, {5,7}, {5,14},
}};

void build_pairs() {
    map<pair<int,int>,int> id;
    for (int k=W; k<N; ++k) id[slots[k-W]]=k;
    auto rep = [&](int i, int j) -> pair<int,int> {
        auto it = id.find(minmax(i,j));
        if (it==id.end()) return minmax(i,j);
        return {it->second,-1};
    };
    for (int k=0; k<N; ++k) {
        auto [i,j] = k<W ? pair{k,k} : slots[k-W];
        for (auto [a,b,c]:single_rules) if (a==i)
            for (auto [d,e,f]:single_rules) if (d==j) {
                auto [g,h] = rep(b,e);
                auto [u,v] = rep(c,f);
                if (h<0 || v<0) double_rules.push_back({k,g,h,u,v});
            }
    }
}

using Table = array<int,N>;
array<vector<Double>,N> lefter,righter;
array<vector<array<int,6>>,2*N-W> lmix,rmix,bothmix;
bool boosted(const Table& z,int k) {
    auto [i,j]=slots[k-W];
    return z[k]!=missing && (z[i]==missing || z[j]==missing || z[k]>z[i]+z[j]);
}
int ceil_half(int p) { return (p+(p>0))/2; }

int sum_bound(const Table& t, int i, int j) {
    int k=ord[i][j], z=both(t[i],t[j]);
    return k<W?z:max(z,t[unordered_slot(k)]);
}
void apply_sum(Table& t, int k, int value) {
    if (value==missing) return;
    int h=unordered_slot(k);
    t[h]=max(t[h],k<W?ceil_half(value):value);
}
Table add(const Table& x, const Table& y, int bonus) {
    Table z;
    z.fill(missing);
    for (auto [k,i,j]:single_rules) {
        if (x[i]==missing || y[j]==missing) continue;
        z[k]=max(z[k],x[i]+y[j]+bonus);
    }
    if (audit) {
        for (auto [k,a,b,c,d]:ordered) {
            int p=both(sum_bound(x,a,c),sum_bound(y,b,d));
            if (p!=missing) apply_sum(z,k,p+2*bonus);
        }
        return z;
    }
    auto offer=[&](const Double& d0) {
        auto [k,a,b,c,d]=d0;
        if (x[a]==missing || (b>=0 && x[b]==missing) ||
            y[c]==missing || (d>=0 && y[d]==missing)) return;
        int p=2*bonus+x[a]+(b<0?0:x[b])+y[c]+(d<0?0:y[d]);
        z[k]=max(z[k],k<W?ceil_half(p):p);
    };
    for (int k=W;k<N;++k) {
        if (boosted(x,k)) for (auto h:lefter[k]) offer(h);
        if (boosted(y,k)) for (auto h:righter[k]) offer(h);
    }
    return z;
}

void clip(Table& z) {
    for (int k=W; k<N; ++k) {
        auto [i,j]=slots[k-W];
        if (z[i]!=missing && z[j]!=missing) z[k]=max(z[k],z[i]+z[j]);
    }
    for (int k=0; k<N; ++k) {
        int lim=k<W?cap:2*cap;
        z[k]=z[k]<-2*lim?missing:min(z[k],lim);
    }
}
bool weak(const Table& x, const Table& y) {
    for (int k=0; k<N; ++k) if (x[k]>y[k]) return false;
    return true;
}

Table leaf(bool allow, bool counts) {
    Table t;
    t.fill(missing);
    if (allow) t[0]=t[3]=1;
    t[1]=counts?-3:1;
    clip(t);
    return t;
}

// C4 rooted at 0, target {0,2}. The only ordinary jumps fill a hole
// with two consecutive occupied predecessors in one of the orientations.
Table square() {
    Table t;
    t.fill(missing);
    for (int k=0; k<W; ++k) {
        set<pair<int,size_t>> states;
        vector<pair<int,size_t>> todo{{15,0}};
        while (!todo.empty()) {
            auto [p,i]=todo.back();
            todo.pop_back();
            if (!states.emplace(p,i).second) continue;
            if (i==words[k].size()) {
                if (!(p&10)) t[k]=max(t[k],-4+4*((p&1)+((p>>2)&1)));
            } else {
                char c=words[k][i];
                if (c==((p&1)?'D':'C')) todo.emplace_back(p^1,i+1);
                for (int bit:{2,8}) if ((p&1) && c==((p&bit)?'U':'L'))
                    todo.emplace_back(p^1^bit,i+1);
            }
            for (int u=0; u<4; ++u) for (int step:{1,3}) {
                int pairbits=(1<<u)|(1<<((u+step)%4));
                int hole=1<<((u+2)%4);
                if ((p&pairbits)==pairbits && !(p&hole))
                    todo.emplace_back(p^pairbits^hole,i);
            }
        }
    }
    clip(t);
    return t;
}

Table combine(const Table& x, const Table& y) {
    Table z=add(x,y,0);
    clip(z);
    return z;
}

// Ordered scores for different choices of the upper endpoint.
vector<array<int,6>> carry, cross;
void build_mixed() {
    for (int i=0; i<W; ++i) for (int j=0; j<W; ++j) ord[i][j]=i==j?i:-1;
    for (int k=W; k<N; ++k) {
        auto [a,b]=slots[k-W];
        ord[a][b]=k;
        ord[b][a]=k+N-W;
    }
    for (int i=0; i<W; ++i) for (int j=0; j<W; ++j)
        if (ord[i][j]>=0) indices[ord[i][j]]={i,j};
    for (auto [u,a,b]:single_rules) for (auto [v,c,d]:single_rules)
        if (ord[u][v]>=0) ordered.push_back({ord[u][v],a,b,c,d});
    for (int k=0; k<R; ++k) {
        auto [i,j]=indices[k];
        assert(ord[i][j]==k);
        for (auto [u,a,b]:single_rules) if (u==i)
            for (auto [v,c,d]:single_rules) if (v==j) {
                int o=ord[b][d]>=W?unordered_slot(ord[b][d]):-1;
                if (ord[a][c]>=0 || o>=0) carry.push_back({k,a,b,c,d,o});
                if (ord[b][d]>=0) cross.push_back({k,a,c,b,d,ord[b][d]});
            }
    }
}

struct Choice {
    Table x,y;
    array<int,R> mix;
    Choice(const Table& a, const Table& b): x(a),y(b) {
        for (int k=0; k<R; ++k) {
            auto [i,j]=indices[k];
            mix[k]=both(x[i],y[j]);
        }
    }

    int sum_mixed(int i,int j) const {
        int k=ord[i][j], z=both(x[i],y[j]);
        return k<0?z:max(z,mix[k]);
    }
    Choice append(const Table& t) const {
        Choice q(combine(x,t),combine(y,t));
        auto offer=[&](const array<int,6>& h){auto [k,a,b,c,d,o]=h;
            int left=ord[a][c]>=0?mix[ord[a][c]]:both(x[a],y[c]);
            int right=o>=0?t[o]:both(t[b],t[d]);
            q.mix[k]=max(q.mix[k],both(left,right));
        };
        if (audit) {
            for (auto [k,a,b,c,d]:ordered)
                q.mix[k]=max(q.mix[k],both(sum_mixed(a,c),sum_bound(t,b,d)));
        } else {
            for (int k=0; k<R; ++k) {
                auto [i,j]=indices[k];
                if (mix[k]>both(x[i],y[j])) for (auto h:lmix[k]) offer(h);
            }
            for (int k=W; k<N; ++k) if (boosted(t,k)) for (auto h:rmix[k]) offer(h);
        }
        for (int& z:q.mix) z=z< -4*cap?missing:min(z,2*cap);
        return q;
    }

    // Either left0 with x, or left1 with y. Missing one target costs 4.
    Table close(const Table& left0, const Table& left1, int cost0, int cost1) const {
        Table z=add(left0,x,-cost0), w=add(left1,y,-cost1);
        for (int j=0; j<N; ++j) z[j]=max(z[j],w[j]);
        if (audit) {
            for (auto [k,a,b,c,d]:ordered) {
                int h=both(both(left0[a],left1[c]),sum_mixed(b,d));
                if (h!=missing) apply_sum(z,k,h-cost0-cost1);
            }
        } else for (int ki=0;ki<R;++ki) {
            auto [i,j]=indices[ki];
            if (mix[ki]<=both(x[i],y[j])) continue;
            for(auto [k,a,c,b,d,o]:bothmix[ki]) {
                assert(ord[b][d]==o);
                int h=both(both(left0[a],left1[c]),mix[o]);
                if (h==missing) continue;
                h-=cost0+cost1;
                int p=unordered_slot(k);
                z[p]=max(z[p],k<W?ceil_half(h):h);
            }
        }

        clip(z);
        return z;
    }
};
bool weak(const Choice& x, const Choice& y) {
    if (!weak(x.x,y.x) || !weak(x.y,y.y)) return false;
    for (int k=0; k<R; ++k) if (x.mix[k]>y.mix[k]) return false;
    return true;
}

template<class T> struct Entry {
    T t;
    int generation;
};
template<class T> struct Family {
    vector<Entry<T>> members;
    bool store(const T& z, int g) {
        for (const auto& e:members) if (weak(e.t,z)) return false;
        assert(g>=0); // During final full verification, additions are forbidden.
        erase_if(members,[&](const auto& e){return weak(z,e.t);});
        members.push_back({z,g});
        return true;
    }
};
// For an alternating edge, the first game may require the right
// endpoint empty, the second the left. Their mixed columns have
// opposite orders on the two sides.
array<vector<array<int,6>>,R> flipA,flipB;
void build_flip() {
    for (auto [k,a,b,c,d]:ordered) {
        int p=ord[a][c], q=ord[d][b];
        if (p>=0) flipA[p].push_back({k,a,b,c,d,q});
        if (q>=0) flipB[q].push_back({k,a,b,c,d,p});
    }
}
void lift(Table& t) {
    for (int k=0; k<N; ++k) if (t[k]!=missing) t[k]+=k<W?2:4;
    clip(t);
}

Choice inner(const Choice& l,const Choice& r) {
    Table v=combine(l.y,r.x), s=combine(l.x,r.y);
    for (int j=0; j<N; ++j) s[j]=max(s[j],v[j]);
    Choice z(s,v);
    auto update=[&](int k,int a,int b) {
        int score=both(a,b);
        apply_sum(z.x,k,score);
        z.mix[k]=max(z.mix[k],score);
    };
    if (audit) {
        for (auto [k,a,b,c,d]:ordered) update(k,l.sum_mixed(a,c),r.sum_mixed(d,b));
    } else for (int h=0; h<R; ++h) {
        auto [i,j]=indices[h];
        if (l.mix[h]>both(l.x[i],l.y[j])) for (auto [k,a,b,c,d,q]:flipA[h])
            update(k,l.mix[h],q<0?both(r.y[b],r.x[d]):r.mix[q]);
        if (r.mix[h]>both(r.x[i],r.y[j])) for (auto [k,a,b,c,d,p]:flipB[h])
            update(k,p<0?both(l.x[a],l.y[c]):l.mix[p],r.mix[h]);
    }
    for (int k=0; k<R; ++k) {
        auto [i,j]=indices[k];
        if (k<W) z.mix[k]=max(z.mix[k],both(v[k],v[k]));
        else z.mix[k]=max(z.mix[k],v[unordered_slot(k)]);
        z.mix[k]=max(z.mix[k],both(z.x[i],v[j]));
    }
    clip(z.x);
    return z;
}

// Round a lower bound up using the parity of the total weight.
// For a pair of games the sum is congruent to twice that weight modulo four.
void round_table(Table& a, int parity) {
    for (int k=0; k<N; ++k) if (a[k]!=missing) {
        int mult=k<W?1:2;
        a[k]+=(mult*parity-a[k]) & (2*mult-1);
    }
}
void round_choice(Choice& p, int parity) {
    round_table(p.x,parity);
    round_table(p.y,parity);
    for (int& u:p.mix) if (u!=missing) {
        if (parity) u+=(2-u)&3;
        else u=u< -4*cap?missing:min(2*cap,u+((-u)&3));
    }
}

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
    build_rules();
    build_pairs();
    build_mixed();
    build_flip();
    for (auto t:double_rules) {
        if (t[2]<0) lefter[t[1]].push_back(t);
        if (t[4]<0) righter[t[3]].push_back(t);
    }
    for (auto t:carry) {
        if (ord[t[1]][t[3]]>=0) lmix[ord[t[1]][t[3]]].push_back(t);
        if (t[5]>=0) rmix[t[5]].push_back(t);
    }
    for (auto t:cross) bothmix[t[5]].push_back(t);
    std::cout<<"rules "<<single_rules.size()<<" "<<double_rules.size()
             <<" "<<carry.size()<<" "<<cross.size()<<" "<<ordered.size()<<"\n";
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
