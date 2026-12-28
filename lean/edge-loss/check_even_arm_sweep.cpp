// EvenArmSweep.md. Alternating assignments on a perfectly matched
// connector path. When the right end lies outside the independent set,
// both vertices of the next exceptional pair have designated neighbours.
#define CHECK_ODD_ARM_SWEEP
#include "check_odd_arm_sweep.cpp"

namespace even_arm_sweep {
using namespace odd_arm_sweep;

struct Even: Sweep {
    void init(){
        bare_ids=full(extend(B,bare));
        reduce_extras();
        erase_if(ordinary[A],[&](const Kids& t){
            for(int i:t)if(cost({i})>=0)return true;
            return t.size()==2&&cost(t)>=0;
        });
        cout<<"extra A "<<ordinary[A].size()<<endl;
    }

    // The fork with two distinct markers can have five children.
    // Use just the splits into three processed first and two left.
    void fork_add(Kids& out,const Kids& g){
        if(g.size()<5){adds(out,B,g);return;}
        check(g.size()==5);
        Table h(B);
        for(int mask=1;mask<32;mask++)if(__builtin_popcount(mask)==3){
            Kids p,t;
            for(int j=0;j<5;j++)(mask>>j&1?p:t).push_back(g[j]);
            int w=loop(p);
            if(w==none)continue;
            plus_table(h,raw(B,t),w);
            for(int i:out)if(h.above(T[i]))return;
        }
        retain(out,clip(h));
    }

    Kids distinct(bool fork,const Lists& arms){
        Kids out;
        if(fork){
            for(int i:anchors)for(int j:full(marked))for(auto& t:arms)
                fork_add(out,prepend(i,prepend(j,t)));
        }else{
            Kids y;
            for(int i:anchors)for(auto& t:arms)adds(y,B,prepend(i,t));
            auto lists=loose(y,B);
            for(int i:anchors)for(auto& t:lists)adds(out,B,prepend(i,t));
        }
        return out;
    }

    Kids shared_path(const Lists& arms){
        Kids out;
        // When x keeps some ordinary children, place the marked
        // branch at x. A list of size one then contains an ordinary
        // child, not just the incoming arm.
        auto lists=loose(extra_b(bare_ids),B);
        for(int i:anchors)for(auto& t:lists)if(t.size()>1)adds(out,B,prepend(i,t));
        for(int i:anchors)for(auto& t:ordinary[B])if(!t.empty())adds(out,B,prepend(i,t));
        // Otherwise move the same marker between x and y.
        for(auto& t:arms){
            auto j=save(make<false>(B,t).up);
            for(int i:anchors){
                auto h=make<false>(B,{i,j}).up;
                if(any_of(out.begin(),out.end(),[&](int k){return h.above(T[k]);}))continue;
                auto m=save(make<false>(B,prepend(i,t)).up);
                plus_table(h,make<false>(B,{m}).up,0);
                retain(out,h);
            }
        }
        return out;
    }

    Kids shared_fork(const Lists& arms){
        Kids y,out;
        // Decide whether y has ordinary children left before using
        // borrowing. The marker may leave y in the empty case.
        for(int i:anchors)for(auto& t:original)if(!t.empty())adds(y,B,prepend(i,t));
        for(int j:y)for(auto& t:arms)adds(out,B,prepend(j,t));
        int j=save(side({}).up);
        for(int i:anchors){
            auto m=save(make<false>(B,{i}).up);
            for(auto& t:arms){
                auto h=make<false>(B,prepend(m,t)).up;
                if(any_of(out.begin(),out.end(),[&](int k){return h.above(T[k]);}))continue;
                plus_table(h,make<false>(B,prepend(i,prepend(j,t))).up,0);
                retain(out,h);
            }
        }
        return out;
    }

    Kids marked_cluster(){
        auto arms=loose(bare_ids,B);
        Kids ids;
        for(int k=0;k<4;k++){
            auto z=k<2?distinct(k,arms):k==2?shared_path(arms):shared_fork(arms);
            check(!z.empty());
            for(int i:z)retain(ids,clip(T[i]));
            cout<<"cluster "<<k<<" "<<z.size()<<" merged "<<ids.size()<<endl;
        }
        return ids;
    }

    Ends extend_one(int q,const Ends& x){
        auto out=step(q,x);
        if(q==A)for(int i:full(x))for(auto& t:ordinary[q])if(!t.empty()){
            auto z=make<true>(q,prepend(i,t));
            z.down=clip(z.down);
            keep(out,z);
        }
        return out;
    }
    Ends pair_step(int q,const Ends& x){
        return extend_one(1-q,extend_one(q,x));
    }

    // Each newly inserted representative is processed once, unless
    // replaced by a weaker one before it reaches the next frontier.
    Ends closure(int q,const Ends& a){
        Ends even=a,front=a,odd;
        for(int j=0;;j++){
            Ends middle,next;
            auto put=[](Ends& all,Ends& fresh,const Ends& candidates){
                for(auto& t:candidates)
                    if(none_of(all.begin(),all.end(),[&](auto& e){return t.above(e);})){
                        keep(all,t);
                        keep(fresh,t);
                    }
            };
            put(odd,middle,extend_one(q,front));
            put(even,next,extend_one(1-q,middle));
            if(next.empty()){
                cout<<"closure "<<j+1<<" odd "<<odd.size()<<" even "<<even.size()<<endl;
                return even;
            }
            front=std::move(next);
        }
    }
    void test(int first,const Ends& l,const Kids& cluster){
        auto a=pair_step(first,l);
        auto b=wrap(cluster);
        int q=1-first;
        b=closure(q,pair_step(q,pair_step(q,b)));
        long bad=0;
        for(auto& u:a)for(auto& v:b)bad+=!plain(u,v);
        cout<<"cut "<<name(first)<<name(q)<<" left "<<a.size()<<" right "<<b.size()
            <<" total "<<a.size()*b.size()<<" bad "<<bad<<endl;
        check(!bad&&!a.empty()&&!b.empty());
    }
    void run(){
        auto l=seeds();
        init();
        auto right_a=right(0);
        for(int i:right(1))retain(right_a,clip(T[i]));
        test(B,l,right_a);
        test(A,l,marked_cluster());
    }
};
}

#ifndef CHECK_EVEN_ARM_SWEEP
int main(){
    induction();
    even_arm_sweep::Even u;
    u.run();
}
#endif
