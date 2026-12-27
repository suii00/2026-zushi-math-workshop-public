// ThreePlusOne.md. Left arm of length three with an internal
// matching edge. Right arm of length one. On the path use a new
// exchange at u if there is no permissible extra target there.
#define CHECK_INTERNAL_SPLIT
#include "check_internal_split.cpp"

namespace three_plus_one {
using namespace internal_split;
using Arms=array<Ends,2>;

Ends unite(int q,const Ends& a,const Ends& b){
    Ends z;
    for(auto* group:{&a,&b})for(auto& y:*group){
        check(y.up.tag==q&&y.down.tag==q);
        keep(z,y);
    }
    return z;
}

struct Three: Internal {
    // Extend by one vertex of type q. Merge the two previous
    // colours only *after* extending. Never use an A-A edge.
    Ends inner(int q,const Arms& h){
        auto z=extend(q,h[B]);
        return q==A?z:unite(B,z,extend(B,h[A]));
    }
    Ends outer(int q,const Arms& h){
        auto ids=full(h[B]);
        if(q==A)return external(A,ids,{&h[B]});
        auto more=full(h[A]);
        ids.insert(ids.end(),more.begin(),more.end());
        return external(B,ids,{&h[B],&h[A]});
    }
    Arms outside_pair(const Ends& base){
        Arms z;
        for(int q:{A,B})z[q]=external(q,full(base),{&base});
        return z;
    }
    // M followed by E, E followed by M, or an alternating triple
    // with an exposed end. M means one edge, E means one vertex.
    Arms three(const Ends& base,const Arms& e,bool exposed){
        Arms m,em_first,z;
        for(int q:{A,B}){
            m[q]=extend(q,extend(1-q,base));
            em_first[q]=inner(q,e);
        }
        for(int q:{A,B}){
            auto me=outer(q,m);
            auto em=extend(q,em_first[1-q]);
            z[q]=unite(q,me,em);
            cout<<"type "<<name(q)<<" ME "<<me.size()<<" EM "<<em.size();
            if(q==A&&exposed){
                auto u=bare_a(extend(B,bare_a(base)));
                z[q]=unite(q,z[q],u);
                cout<<" U "<<u.size();
            }
            cout<<" total "<<z[q].size()<<endl;
        }
        return z;
    }

    static void exchange(Table& a){
        for(int i=0;i<N;i++)if(a.cells[i]!=none)
            a.cells[i]+=2*((i/D>=W)+(i%D>=W));
    }
    // The root u of the pair has a common edge to d in every
    // placement. A reservation on that edge permits the exchange,
    // regardless of which side of the edge contains the opening.
    Ends bonus_at_u(){
        Ends nonleaf;
        for(int i:anchors)if(T[i].gain()==none)
            for(auto& t:ordinary[B])keep(nonleaf,side(prepend(i,t)));
        auto arm=extend(B,nonleaf);
        for(auto& y:arm){
            exchange(y.up);
            exchange(y.down);
        }
        return bare_a(arm);
    }
    void both(){
        auto base=seeds();
        auto e=outside_pair(base);
        auto l=three(base,e,true);
        auto u=uncovered();
        auto fixed=bare_a(base),swap=bonus_at_u();
        auto improved=unite(A,fixed,swap);
        cout<<"uncovered strong "<<fixed.size()<<" swap "<<swap.size()
            <<" both "<<improved.size()<<endl;

        // Path. Cut xy, so no cross reservation is allowed.
        Arms left,right;
        for(int q:{A,B}){
            left[q]=extend(B,l[q]);
            right[q]=extend(B,e[q]);
        }
        auto end=extend(B,improved);
        for(int p:{A,B}){
            for(int q:{A,B})pair_test("path "+name(p)+name(q),left[p],right[q],true);
            pair_test("path "+name(p)+"U",left[p],end,true);
        }

        // Fork. At x the arm from d meets the marked y. The
        // ordinary version of the uncovered arm suffices here.
        auto weak=unite(A,e[A],u);
        auto ids=full(marked);
        for(int q:{A,B}){
            auto x=join(B,ids,q==A?weak:e[B]);
            for(int p:{A,B})pair_test("fork "+name(p)+name(q),l[p],x,p==B);
        }
    }
};
}
#ifndef CHECK_THREE_PLUS_ONE
int main(){
    induction();
    three_plus_one::Three v;
    v.both();
}
#endif
