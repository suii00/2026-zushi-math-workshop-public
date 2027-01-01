// Contacts.md. A contact can be reserved for the last or penultimate step.
#include "../cover/cycle_tables.hpp"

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

bool strict_cost(const Table& t) {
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
}

using Tables=Family<Table>;
struct Row {
    Tables white,black,other;
    Family<Choice> open;
};
using Rows=array<Row,2>;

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

// white, open, black, other represent T, II, G, E in the text.
void grow(Rows& rows) {
    Count products=0;
    auto step=[&](int gen) {
        bool changed=false;
        const auto prev=rows;
        auto save=[&](auto& f,const auto& t) {
            if(gen<0)add_count(products);
            changed|=f.store(t,gen);
        };
        if(gen<=0) {
            save(rows[0].open,pending());
            save(rows[0].white,one_white());
            if(!gen)return changed;
        }
        for(int a:{0,1}) {
            const auto& l=prev[a];
            for(const auto& p:l.open.members)
                save(rows[1-a].black,close_black(p.t,1-a));
            for(int b:{0,1}) {
                const auto& r=prev[b];
                int s=a^b;
                for(const auto& g:r.black.members) {
                    for(const auto& t:l.white.members)save(rows[s].white,join(t.t,g.t,s));
                    for(const auto& u:l.open.members)save(rows[s].open,extend(u.t,g.t,s));
                }
                for(const auto& g:l.black.members) {
                    for(const auto& t:r.white.members) {
                        auto z=join(g.t,t.t,s);
                        save(rows[s].black,z);
                        save(rows[s].other,z);
                    }
                    for(const auto& e:r.other.members)save(rows[s].black,join(g.t,e.t,s));
                }
            }
        }
        return changed;
    };
    for(int g=0;step(g);++g)assert(g<45);
#ifdef FULL_CONTACTS
    audit=true;
#endif
    assert(!step(-1));
    cout<<"generated "<<products<<'\n';
}

void contacts(const Rows& rows) {
    const Table occupied=leaf(true,true), empty=leaf(false,false);
    const Choice base(leaf(true,false),empty);
    array<Family<Choice>,2> y;
    array<vector<Table>,2> possible;
    for(int s:{0,1}) {
        const auto& r=rows[s];
        for(const auto& x:r.white.members) {
            if(x.t[0]!=missing)continue;
            assert(x.t[W]>=-4);
            if(x.t[W]==-4)possible[s].push_back(x.t);
        }
        cout<<"type "<<s<<" T II G E, contacts "<<r.white.members.size()<<" "
            <<r.open.members.size()<<" "<<r.black.members.size()<<" "
            <<r.other.members.size()<<" "<<possible[s].size()<<'\n';
    }
    Count products=0;
    auto step=[&](int g) {
        bool changed=false;
        auto old=y;
        if(g<=0) {
            changed|=y[0].store(base,g);
            if(g==0)return changed;
        }
        for(int a:{0,1})for(const auto& t:old[a].members)
            for(int b:{0,1})for(const auto& x:possible[b]) {
                if(g<0)add_count(products);
                changed|=y[a^b].store(extend(t.t,x,a^b),g);
            }
        return changed;
    };
    const bool verify=audit;
#ifndef FULL_PREFIX
    // Keep generation fixed when comparing the two final checks.
    audit=false;
#endif
    for(int g=0;step(g);++g)assert(g<45);
    audit=verify;
    assert(!step(-1));
    cout<<"prefixes "<<y[0].members.size()<<" "<<y[1].members.size()
        <<", products "<<products<<'\n';

    // The black count before attaching x is odd in the components and
    // even after including the center. Thus every final score is 0 mod 4.
    auto strict=[&](const Choice& u,const Table& t) {
        auto z=extend(u,t,1).close(empty,occupied,4,0);
        round4(z,0);
        return strict_cost(z);
    };
    array<vector<Table>,3> types;
    Count last=0;
    for(int b:{0,1})for(const auto& x:possible[b]) {
        bool keep=false;
        for(const auto& v:y[b^1].members) {
            add_count(last);
            if(!strict(v.t,x))keep=true;
        }
        if(!keep)continue;
        int f=x[1],m=x[2];
        assert(-2<=f && f<=2 && f%2==0 && f+m==-4);
        assert((b==0)==(f==0));
        types[(f+2)/2].push_back(x);
    }
    cout<<"last "<<last<<" left "<<types[0].size()<<" "<<types[1].size()
        <<" "<<types[2].size()<<'\n';

    Count two=0;
    for(const auto& x:types[2])for(int s:{0,1,2})for(const auto& t:types[s]) {
        int q=s!=1;
        for(const auto& v:y[q].members) {
            add_count(two);
            assert(strict(extend(v.t,x,1^q),t));
        }
    }
    assert(two);
    cout<<"two "<<two<<'\n';

    // A non-leaf at the contact has at least two black children in a
    // suitable spanning tree. Complete the last join without pruning.
    Count roots=0,filtered=0,tested=0;
    for(int i:{0,1})for(const auto& q:rows[i].white.members) {
        if(q.t[0]!=missing)continue;
        for(const auto& d:rows[1-i].black.members) {
            add_count(roots);
            auto t=join(q.t,d.t,1);
            if(t[W]>-4||t[1]>-2||t[2]>-2)continue;
            add_count(filtered);
            for(const auto& a:y[0].members) {
                add_count(tested);
                assert(strict(a.t,t));
            }
        }
    }
    assert(tested);
    cout<<"nonleaf "<<roots<<" filtered "<<filtered<<" tested "<<tested<<'\n';
}
} // namespace

int main() {
    initialize_tables();
    assert(words[1]=="D" && words[2]=="U" && slots[0]==make_pair(1,2));
    Rows rows;
    grow(rows);
    contacts(rows);
}
