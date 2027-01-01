// Three.md. White scores on a spanning tree with two surplus whites.
#define ALL_Q
#include "../cover/cycle_tables.hpp"

namespace {
constexpr int last=9; // 8,9 mean at least 8, with the indicated parity.
int bin(int a) {
    assert(0<=a && a<=2*last+1);
    return a<8?a:8+(a&1);
}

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

bool strict_cost(const Table& t) {
#ifdef OPENINGS_ONLY
    // Also used by research-round-36/root/Openings.md.
    assert((slots[0]==pair{1,2}));
    return t[1]>0 || t[2]>-4 || t[W]>-4;
#else
    array<int,W> correction{};
    for (int i=0; i<W; ++i) {
        for (char c:words[i]) {
            if (c=='U') correction[i]+=4;
            if (c=='C' || c=='L') correction[i]-=4;
        }
        if (t[i]!=missing && t[i]+correction[i]>0) return true;
    }
    for (int i=W; i<N; ++i) {
        auto [a,b]=slots[i-W];
        if (t[i]!=missing && t[i]+correction[a]+correction[b]>0) return true;
    }
    return false;
#endif
}

using Tables=Family<Table>;
struct Row {
    Tables white,black,other,d[3];
    Family<Choice> open;
};
using Rows=array<Row,last+1>;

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

void build(Rows& rows) {
    Count products=0;
    auto step=[&](int gen) {
        bool changed=false;
        auto prev=rows;
        auto save=[&](auto& f,const auto& t) {
            if(gen<0)add_count(products);
            changed|=f.store(t,gen);
        };
        if(gen<=0) {
            save(rows[0].open,pending());
            save(rows[0].white,one_white());
            if(!gen)return changed;
        }
        for(int a=0;a<=last;a++) {
            const auto& left=prev[a];
            for(const auto& p:left.open.members)if(gen<0||p.generation==gen-1) {
                int s=bin(a+1);
                save(rows[s].black,close_black(p.t,s));
            }
            for(int h=0;h<=last;h++) {
                const auto& right=prev[h];
                int s=bin(a+h),w=bin(s+1);
                auto recent=[&](int x,int y){return gen<0||max(x,y)==gen-1;};
                for(const auto& q:right.black.members) {
                    for(const auto& z:left.white.members)if(recent(q.generation,z.generation)) {
                        save(rows[s].white,join(z.t,q.t,s));
                        auto u=join(q.t,z.t,s);
                        save(rows[s].other,u);
                        // The exceptional black has two nontrivial white children.
                        save(rows[s].d[a>0&&h>=2?1:0],u);
                    }
                    for(const auto& z:left.other.members)if(recent(q.generation,z.generation))
                        save(rows[s].d[0],join(q.t,z.t,s));
                    for(const auto& p:left.open.members)if(recent(q.generation,p.generation))
                        save(rows[s].open,extend(p.t,q.t,s));
                }
                // The exceptional part is attached last at each white ancestor.
                for(int k=0;k<3;k++)for(const auto& q:right.d[k].members)
                    for(const auto& p:left.open.members)if(recent(q.generation,p.generation)) {
                        auto u=extend(p.t,q.t,s);
                        save(rows[w].d[k==1&&a==0?2:0],close_black(u,w));
                    }
            }
        }
        return changed;
    };
    int gen=0;
    while(step(gen))assert(++gen<80);
#ifdef FULL_THREE
    audit=true;
#endif
    assert(!step(-1));
    cout<<"generation "<<gen<<", products "<<products<<'\n';
}

void shape(const Rows& rows) {
    Count full=0,arms=0;
    for(int s=1;s<=last;s++)for(const auto& v:rows[s].white.members) {
        assert(v.t[W]>=-4);
        add_count(arms);
    }
    for(int k=0;k<3;k++) {
        Count tied=0;
        for(const auto& v:rows[8].d[k].members) {
            auto t=join(one_white(),v.t,8);
            add_count(full);
            if(!strict_cost(t)) {
                assert(k==2);
                add_count(tied);
            }
        }
        cout<<"type "<<k<<" rows "<<rows[8].d[k].members.size()<<" possible "<<tied<<'\n';
    }
    assert(arms&&full);
    cout<<"arms "<<arms<<", full "<<full<<'\n';
}

// The two arms have the same parity. Compare both opening words and
// their sum with ceil(alpha/2), floor(alpha/2), and alpha.
bool fits(const Table& t,int s,int extra) {
    int d=(s&1)?-2:0;
    return t[1]<=d+extra && t[2]<=-4-d+extra && t[W]<=-4+2*extra;
}

void compare_arms(const Rows& rows,bool six=false) {
    assert(words[1]=="D" && words[2]=="U" && slots[0]==make_pair(1,2));
    Count tests=0,ties=0,remain=0;
    for(int a=1;a<=last;a++)for(int h=1;h<=last;h++) {
        if(six ? a+h!=6 : ((a+h)%2!=0 || a+h<8))continue;
        for(const auto& u:rows[a].white.members)for(const auto& v:rows[h].open.members) {
            int s=a+h+1;
            auto z=join(close_black(v.t,h+1),u.t,s);
            auto p=extend(pending(),z,s);
            auto y=close_black(p,s+1);
            auto x=join(one_white(),y,s+1);
            add_count(tests);
            if(strict_cost(x))continue;
            add_count(ties);
            if(!fits(u.t,a,0)||!fits(v.t.x,h,1))continue;
            if(six)assert((a==2&&h==4)||(a==3&&h==3)||(a==4&&h==2));
            else assert((a==4||a==6||h==4||h==6) && a%2==0);
            add_count(remain);
            cout<<"arms left "<<a<<" "<<h<<'\n';
        }
    }
    assert(tests&&ties&&remain);
    cout<<"pairs "<<tests<<" tied "<<ties<<" remaining "<<remain<<'\n';
    if(six)return;
    for(int s:{4,6}) {
        Count nonleaf=0;
        for(int a=1;a<s;a++)for(const auto& u:rows[a].white.members)
            for(const auto& q:rows[s-a].black.members) {
                assert(!fits(join(u.t,q.t,s),s,0));
                add_count(nonleaf);
            }
        assert(nonleaf);
        cout<<"nonleaf "<<s<<" products "<<nonleaf<<'\n';
    }
}
} // namespace

int main() {
    initialize_tables();
    Rows rows;
    build(rows);
    shape(rows);
    compare_arms(rows);
#ifdef SIX_MORE
    // ExtraLeaves.md: the two arm sizes add up to six when tau is eight.
    compare_arms(rows,true);
#endif
}
