// Finite induction for BlockDegree.md and BlockCharge.md. Use the ordinary bridge generator
// without its scores, joint columns or restrictions on the order of joining.
#define CHECK_TREE_OPTIMAL
#include "check_tree_cost.cpp"
#include <stdexcept>

namespace {
constexpr int len = 11, width = 2*len;
const array<string,len> alphabet = {"","D","U","DC","DD","DL","UC","DU","UL","UD","UCU"};
vector<Triple> bridge_rules;
array<int,len> cost;

void check(bool ok) {
    if (!ok) throw runtime_error("failed block degree check");
}

void bridges() {
    build_rules();
    array<int,S> id;
    id.fill(-1);
    for (int i=0; i<len; ++i) {
        int j=index_of(alphabet[i]);
        id[j]=2*i;
        id[j+1]=2*i+1;
        for (char c:alphabet[i]) cost[i]+=c=='D'?0:(c=='U'?-3:3);
    }
    for (auto [k,i,j]:single_rules)
        if (id[k]>=0 && id[i]>=0 && id[j]>=0)
            bridge_rules.push_back({id[k],id[i],id[j]});
}

struct Bound {
    int t, rem;
    array<int,width> v;
    Bound(int bit, int residue):t(bit),rem(residue) { v.fill(missing); }

    void trim() {
        for (int &x:v) if (x!=missing) {
            check((x-rem)%3==0);
            x=x < -6 ? missing : min(x,3+rem);
        }
    }
    bool good() const {
        for (int i=0;i<len;++i) if (v[2*i]>=cost[i]) return true;
        return false;
    }
    bool below(const Bound &q) const {
        if (t!=q.t || rem!=q.rem) return false;
        for (int i=0;i<width;++i) if (v[i]>q.v[i]) return false;
        return true;
    }
};

using List=vector<Bound>;
bool contains_lower(const List &f,const Bound &q) {
    return any_of(f.begin(),f.end(),[&](const auto &p){ return p.below(q); });
}
void insert_lower(List &f,const Bound &q) {
    if (contains_lower(f,q)) return;
    erase_if(f,[&](const auto &p){return q.below(p);});
    f.push_back(q);
}

Bound point() {
    Bound e(1,1);
    e.v[0]=e.v[6]=1;   // empty word, DC
    e.v[2]=e.v[3]=-2;  // D
    return e;
}
Bound link_roots(const Bound &p,const Bound &q) {
    Bound b(p.t*(1-q.t),(p.rem+q.rem)%3);
    for (auto [k,i,j]:bridge_rules) if (p.v[i]!=missing && q.v[j]!=missing)
        b.v[k]=max(b.v[k],p.v[i]+q.v[j]+3*p.t*q.t);
    b.trim();
    return b;
}
// Compare each claimed individual bound on short paths with the larger
// alphabet of the tree computation, converting the score through g-alpha.
void short_paths() {
    auto ref=leaf();
    auto b=point();
    for (int n=1;n<=6;++n) {
        Profile expected;
        expected.t=b.t;
        expected.singleton=n==1;
        for (int i=0;i<width;++i) if (b.v[i]!=missing) {
            check((b.v[i]-n)%3==0);
            int j=index_of(alphabet[i/2])+i%2;
            expected.v[j]=size_weight*n+peg_weight*((b.v[i]-n)/3);
        }
        check(covers({expected},ref));
        ref=merge_at_root(leaf(),ref);
        b=link_roots(point(),b);
    }
}

Bound best(Bound p,const Bound &q,int bit) {
    check(p.rem==q.rem);
    p.t=bit;
    for (int i=0;i<width;++i) p.v[i]=max(p.v[i],q.v[i]);
    return p;
}
Bound empty_only(Bound b) {
    for (int i=0;i<width;i+=2) b.v[i]=b.v[i+1];
    return b;
}
Bound shift(Bound b,int delta) {
    for (int &x:b.v) if (x!=missing) x+=3*delta;
    b.trim();
    return b;
}
Bound charge_root(const Bound &b,int delta) {
    return best(shift(empty_only(b),delta),shift(b,delta-2),b.t-delta);
}

// Attach two singletons x,y to a connected graph P by xy and one more
// edge. Bit 0 represents x, bit 1 represents y. The new edge meets 'side'.
// Each record contains the word of P, the word at x and the final mask.
vector<Triple> records[2];
void record(int side) {
    set<Triple> output;
    int q=1<<side;
    for (int j=0;j<len;++j) for (const auto &inside:expand(alphabet[j],6))
    for (int i=0;i<len;++i) {
        const auto &top=alphabet[i];
        set<Triple> seen;
        vector<Triple> todo{{0,0,3}};
        while (!todo.empty()) {
            auto [r,s,m]=todo.back();
            todo.pop_back();
            if (!seen.insert({r,s,m}).second) continue;
            char a=r==int(top.size())?0:top[r];
            char c=s==int(inside.size())?0:inside[s];
            if (!a && !c) {
                if (m!=3) output.insert({j,i,m});
                continue;
            }
            auto go=[&](int u,int v,int toggle){todo.push_back({r+u,s+v,m^toggle});};
            if (a=='C' && !(m&1)) go(1,0,1);
            if (a=='D' && (m&1)) go(1,0,1);
            if (a=='L' && m==1) go(1,0,3);
            if (a=='U' && m==3) go(1,0,3);
            if (c=='U' && !(m&q)) go(0,1,q);
            if (c=='L' && (m&q)) go(0,1,q);
            if (c=='C' && m==3) go(0,1,3);
            if (c=='D' && m==q) go(0,1,3);
            if (side==0 && (m&1)) {
                if (c=='D' && a=='U') go(1,1,1);
                if (c=='C' && a=='L') go(1,1,1);
            }
        }
    }
    records[side].assign(output.begin(),output.end());
}
Bound pair_table(const Bound &p,int side,bool more,int r,int h) {
    Bound b(r*(1-h),(p.rem+2)%3);
    for (auto [j,i,m]:records[side]) {
        bool occupied=m&(1<<side);
        int v=p.v[2*j+occupied];
        if (v==missing) continue;
        bool pay=m && (!occupied || more);
        int f=v+2+3*((m!=0)-max(r,h)-2*pay);
        b.v[2*i]=max(b.v[2*i],f);
        if (!(m&1)) b.v[2*i+1]=max(b.v[2*i+1],f);
    }
    b.trim();
    return b;
}

// The actual weight can exceed the sum of the weights of disjoint
// parts. A guaranteed increment and two more units cover all residues.
Bound increase(Bound p,int a) {
    p.rem=(p.rem+a)%3;
    for (int &v:p.v) if (v!=missing) v+=a;
    p.trim();
    return p;
}

enum Kind {Leaf, Two, Three, Cut, Kinds};
using Families=array<List,Kinds>;
using Groups=array<array<array<List,3>,2>,2>;
struct Step {
    const Families &f;
    Families next;
    List non,all;
    bool verify, general;
    long long counts[5]{};
    explicit Step(const Families &input,bool final,bool extend):
        f(input),next(input),verify(final),general(extend) {
        for (int k:{Leaf,Three,Two,Cut}) for (const auto &p:f[k]) insert_lower(non,p);
        all=non;
        all.push_back(point());
    }
    void add(int kind,const Bound &p,int rule) {
        for (int j=0;j<(general?3:1);++j) {
            ++counts[rule];
            auto z=increase(p,j);
            if (verify) check(contains_lower(f[kind],z));
            else insert_lower(next[kind],z);
        }
    }
    void credits(array<List,3> &choices,const Bound &p,int marked) const {
        for (int j=0;j<(general?3:1);++j) {
            auto z=increase(p,2*marked+j);
            insert_lower(choices[z.rem],z);
        }
    }

    // For each of the two possible sides, one neighbour in P suffices.
    void pair_choices(Groups &extra,int more_x,int more_y) const {
        for (int r:{0,1}) for (int h:{0,1}) {
            array<List,3> left,right;
            for (const auto &s:non) {
                if (!(s.t && r) && (more_x || s.t+r==1)) {
                    auto p=pair_table(s,0,more_x,r,h);
                    credits(left,p,more_x==2 || more_y==2);
                }
                if (!(s.t && h) && (more_y || s.t+h==1)) {
                    auto p=pair_table(s,1,more_y,r,h);
                    credits(right,p,more_x==2 || more_y==2);
                }
            }
            for (int w=0;w<3;++w)
                for (const auto &a:left[w]) for (const auto &b:right[w])
                    insert_lower(extra[r][h][w],best(a,b,r*(1-h)));
        }
    }

    // D contains x, Q contains y. The remaining vertices induce P.
    // R=D+P, H=Q+P. Multiplicity flags refer to contacts with P.
    void cycle_case(bool large_d,bool large_q) {
        List single{point()};
        const auto &ds=large_d?non:single;
        const auto &qs=large_q?non:single;
        for (const auto &d:ds) for (const auto &q:qs) {
            auto r=link_roots(d,point()),h=link_roots(q,point());
            auto left=shift(link_roots(r,empty_only(q)),q.t);
            auto right=charge_root(link_roots(d,h),d.t);
            add(large_d?Cut:Two,best(left,right,0),2);
        }
        // When D (resp. Q) is a singleton, the flag is the number of
        // contacts minus one, capped at two. Otherwise no credit is taken.
        int last=general?2:1;
        for (int x=0;x<=(large_d?0:last);++x) for (int y=0;y<=(large_q?0:last);++y) {
            int kind=large_d?Cut:(x?Three:Two);
            const auto &rs=f[large_d?Cut:(x==2?Three:(x?Two:Leaf))];
            const auto &hs=f[large_q?Cut:(y==2?Three:(y?Two:Leaf))];
            Groups extra,left,right;
            if (!large_d && !large_q) pair_choices(extra,x,y);
            for (const auto &q:qs) for (const auto &r:rs) {
                auto z=best(link_roots(r,empty_only(q)),shift(link_roots(r,q),-2),r.t);
                credits(left[q.t][r.t],z,y==2);
            }
            for (const auto &d:ds) for (const auto &h:hs) {
                auto t=link_roots(d,h);
                for (int r=0;r<=d.t;++r) {
                    auto p=charge_root(t,(d.t-r)*(1-h.t));
                    credits(right[r][h.t],p,x==2);
                }
            }
            for (int a:{0,1}) for (int r:{0,1}) for (int h=0;h<=a;++h)
            for (int w=0;w<3;++w) for (const auto &l:left[a][r][w])
            for (const auto &b:right[r][h][w]) {
                auto u=best(shift(l,a*(1-r)*(1-h)),b,r*(1-h));
                if (large_d || large_q) add(kind,u,3);
                else if (!contains_lower(next[kind],u))
                    for (const auto &p:extra[r][h][w]) add(kind,best(u,p,u.t),4);
            }
        }
    }
    void run() {
        for (const auto &q:all) add(Leaf,link_roots(point(),q),0);
        for (const auto &d:non) for (const auto &q:all) add(Cut,link_roots(d,q),1);
        for (bool d:{false,true}) for (bool q:{false,true}) cycle_case(d,q);
    }
    bool done() const {
        for (int k=0;k<Kinds;++k) for (const auto &p:next[k])
            if (!contains_lower(f[k],p)) return false;
        return true;
    }
};
} // namespace

int main(int argc,char **argv) {
    bool general=argc==2 && string(argv[1])=="--general";
    if (argc!=1 && !general) return 2;
    bridges();
    short_paths();
    record(0); record(1);
    Families f;
    int round=0;
    for (;;) {
        ++round;
        Step step(f,false,general);
        step.run();
        if (step.done()) break;
        f=std::move(step.next);
    }
    cout<<"bridge "<<bridge_rules.size()<<" pair "<<records[0].size()<<" "<<records[1].size()<<'\n';
    cout<<"rounds "<<round<<" tables";
    const int vacancy[Kinds]={-3,-5,-4,-4};
    for (int k=0;k<Kinds;++k) {
        cout<<" "<<f[k].size();
        check(!f[k].empty());
        int low=100;
        for (const auto &p:f[k]) {
            check(p.good());
            low=min(low,p.v[2]);
        }
        check(low==vacancy[k]);
    }
    cout<<"\nD minima";
    for (int value:vacancy) cout<<" "<<value;
    check(point().good());
    Step test(f,true,general);
    test.run();
    cout<<"\nfinal checks";
    for (auto c:test.counts) cout<<" "<<c;
    cout<<'\n';
}
