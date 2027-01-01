// Additive.md. Each component can be used before or after normalization.
#define main verify_closure
#include "../cover/check_all.cpp"
#undef main

namespace {
using Rows=Family<Table>;
struct Part {
    Rows g,t,e;
};

struct SumCheck {
    const Table white=leaf(true,true), black=leaf(true,false), empty=leaf(false,false);
    const Choice start{white,empty};
    Table unpaired=white, two, one;
    Rows outside;
    Family<Choice> ii;
    Part base;
    Count checks=0;

    SumCheck() {
        assert(slots[0]==make_pair(1,2) && slots[2]==make_pair(1,7));
        assert(words[1]=="D" && words[2]=="U" && words[7]=="UC");
        for(int j=0;j<N;++j)if(unpaired[j]!=missing)unpaired[j]-=j<W?1:2;
        one.fill(missing);
        one[W]=0;
        two=one;
        two[W+2]=0;
        for(auto k:{A,B,F,White,Black,SpecialPair})for(const auto& row:single)
            for(const auto& a:row[k].members) {
                Table d=a.t;
                assert(d[0]==missing);
                d.q_used=0;
                outside.store(d,0);
            }
        assert(!outside.members.empty());
        base.t.store(unpaired,0);
        ii.store(start,0);
    }

    void count(int gen) {
        if(gen<0)add_count(checks);
    }

    bool save(Rows& f,Table x,int gen) {
        count(gen);
        round_table(x,0);
        return f.store(x,gen);
    }

    bool add_outside(Rows& f,const Table& t,int gen) {
        bool changed=save(f,combine(t,two),gen);
        for(const auto& a:outside.members)
            changed|=save(f,combine(t,a.t),gen);
        return changed;
    }

    bool plain(int gen) {
        const Part b=base;
        const auto pending=ii;
        bool changed=false;
        for(const auto& a:pending.members) {
            changed|=save(base.g,a.t.close(empty,black,0,4),gen);
            for(const auto& q:b.g.members) {
                auto h=a.t.append(q.t);
                round_choice(h,1);
                count(gen);
                changed|=ii.store(h,gen);
            }
        }
        for(const auto& q:b.g.members) {
            changed|=add_outside(base.g,q.t,gen);
            for(const auto& a:b.t.members) {
                changed|=save(base.t,combine(a.t,q.t),gen);
                changed|=save(base.g,combine(q.t,a.t),gen);
                changed|=save(base.e,combine(q.t,a.t),gen);
            }
            for(const auto& a:b.e.members)
                changed|=save(base.g,combine(q.t,a.t),gen);
        }
        return changed;
    }

    // A distinguished component enters once, through an edge incident to S.
    bool marked(Part& p,const Table& chosen,int gen) {
        const auto old=p.g;
        bool changed=false;
        for(const auto& q:base.g.members)
            changed|=save(p.g,combine(q.t,chosen),gen);
        for(const auto& q:old.members) {
            for(const auto& a:base.t.members) {
                changed|=save(p.t,combine(a.t,q.t),gen);
                changed|=save(p.e,combine(q.t,a.t),gen);
            }
            for(const auto& a:base.e.members)
                changed|=save(p.g,combine(q.t,a.t),gen);
            changed|=add_outside(p.g,q.t,gen);
            for(const auto& a:ii.members) {
                auto h=a.t.append(q.t);
                round_choice(h,1);
                changed|=save(p.g,h.close(empty,black,0,4),gen);
            }
        }
        for(const auto& q:base.g.members) {
            for(const auto& a:p.t.members) {
                changed|=save(p.g,combine(q.t,a.t),gen);
                changed|=save(p.e,combine(q.t,a.t),gen);
            }
            for(const auto& a:p.e.members)
                changed|=save(p.g,combine(q.t,a.t),gen);
        }
        return changed;
    }

    int low(const Rows& f,int slot,bool enter=false) {
        assert(!f.members.empty());
        int v=1000;
        for(const auto& a:f.members) {
            if(!enter)v=min(v,a.t[slot]);
            else {
                auto z=combine(two,a.t);
                round_table(z,0);
                v=min(v,z[slot]);
            }
        }
        return v;
    }

    void run() {
        for(int j=1;plain(j);++j)assert(j<80);
        Part a,b;
        for(int j=1;marked(a,one,j);++j)assert(j<50);
        for(int j=1;marked(b,two,j);++j)assert(j<50);
#ifdef AUDIT_SUM
        audit=true;
#endif
        assert(!base.t.store(unpaired,-1) && !ii.store(start,-1));
        assert(!plain(-1));
        cout<<"external "<<outside.members.size()<<", II G T E "<<ii.members.size()
            <<" "<<base.g.members.size()<<" "<<base.t.members.size()<<" "
            <<base.e.members.size()<<", products "<<checks<<endl;
        for(Part* p:{&a,&b}) {
            checks=0;
            assert(!marked(*p,p==&a?one:two,-1));
            cout<<"marked "<<(p==&a?1:2)<<", G T E "<<p->g.members.size()<<" "
                <<p->t.members.size()<<" "<<p->e.members.size()<<", products "<<checks<<endl;
        }
        array<int,8> bounds={
            low(a.t,W),low(b.t,W),low(b.t,W+2),low(b.e,W),low(b.e,W+2),
            low(base.e,W,true),low(b.e,W,true),low(b.e,W+2,true)
        };
        cout<<"minima";
        for(int j=0;j<int(bounds.size());++j) {
            assert(bounds[j]>=(j<6?0:4));
            cout<<" "<<bounds[j];
        }
        cout<<endl;
    }
};
} // namespace

int main() {
    if(verify_closure()!=0)return 1;
    SumCheck{}.run();
    return 0;
}
