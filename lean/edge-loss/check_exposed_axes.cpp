// ExposedAxes.md. Two odd arms can be exposed up to the centre.
// Use a full-only arm projection first, restoring the joint openings
// on the few unresolved triples of signatures.
#define CHECK_PIVOT_ARM_SWEEP
#include "check_pivot_arm_sweep.cpp"

namespace exposed_axes {
using namespace pivot_arm_sweep;

struct Arm {
    Ends z;
    Kids ids,exact;
    map<int,Kids> restore;
    explicit Arm(const Ends& u):z(u),ids(full(z)){
        for(int j=0;j<int(z.size());j++){
            auto h=z[j].up;h.decomp.clear();
            exact.push_back(save(h));
            auto it=find_if(ids.begin(),ids.end(),[&](int i){return h.above(T[i]);});
            check(it!=ids.end());
            restore[*it].push_back(j);
        }
    }
};

struct Exposed:Pivot {
    // Prefer the simple cut. When only the two arms remain at the
    // centre, either one can also supply the initial vacancy.
    Virt centre(const Arm& a,const Arm& b,int i,int j,const Kids& t){
        int l=a.exact[i],r=b.exact[j];
        auto x=make<true>(B,prepend(l,prepend(r,t)));
        if(t.empty()){
            reroot(x,a.z[i],r);
            reroot(x,b.z[j],l);
        }
        return x;
    }
    void triple(const string& label,const Ends& odd,const Ends& third){
        Arm a(odd),b(third),c(odd);
        auto inputs=[&](auto each){
            for(int i:a.ids)for(int j:b.ids)for(auto& t:ordinary[B])each(i,j,t);
        };
        Kids ids,good;
        inputs([&](int i,int j,const Kids& t){
            adds(ids,B,prepend(i,prepend(j,t)));
        });
        for(int h:ids){
            auto u=blank(h);
            if(all_of(c.z.begin(),c.z.end(),[&](auto& y){return fits(u,y);}))
                good.push_back(h);
        }
        int total=0,redo=0,remain=0,exact=0,bad=0;
        inputs([&](int i,int j,const Kids& t){
            ++total;
            auto g=prepend(i,prepend(j,t));
            auto trial=good;
            adds(trial,B,g);
            if(trial==good)return;
            ++redo;
            auto u=make<true>(B,g);
            for(int k=0;k<int(c.z.size());k++)if(!fits(u,c.z[k])){
                ++remain;
                for(int x:a.restore[i])for(int y:b.restore[j]){
                    ++exact;
                    if(fits(centre(a,b,x,y,t),c.z[k])||
                       fits(centre(a,c,x,k,t),b.z[y])||
                       fits(centre(b,c,y,k,t),a.z[x]))continue;
                    ++bad;
                }
            }
        });
        cout<<label<<" third "<<b.z.size()<<" safe "<<good.size()<<"/"<<ids.size()
            <<" inputs "<<total<<" redo "<<redo<<" unresolved "<<remain
            <<" restored "<<exact<<" bad "<<bad<<endl;
        check(!bad&&total>0&&!odd.empty());
    }
    // An exposed p_1 at the near endpoint d ensures all independent
    // neighbours of the far endpoint s have a matching partner.
    // Keep either two such neighbours (no bonus) or one with a bonus.
    Ends far(const Kids& covered,const Kids& leaves){
        Ends group;
        for(int i:covered){
            auto h=T[i];h.decomp.clear();h.tag=X;
            bonus(h);
            h.tag=A;
            int m=save(h);
            for(auto& t:ordinary[A])keep(group,make<true>(B,prepend(m,t)));
        }
        cout<<"far exchange "<<group.size()<<endl;
        int count=0;
        Kids ids;
        for(int i:covered)for(int j:covered)if(j<=i)for(auto& t:ordinary[B]){
            ++count;
            adds(ids,B,prepend(i,prepend(j,t)));
        }
        for(int i:ids)keep(group,blank(i));
        cout<<"far twice "<<count<<" merged "<<group.size()<<endl;
        return join(B,leaves,group);
    }
    void run(){
        auto old=anchors;
        erase_if(anchors,[](int i){return T[i].gain()!=none;});
        auto covered=anchors,leaves=old;
        erase_if(leaves,[](int i){return T[i].gain()==none;});
        check(!covered.empty()&&!leaves.empty());
        auto strong=seeds();
        anchors=old;
        auto l=seeds();
        init();
        solve(l);
        auto first=cyc(l);
        auto finish=[&](const Ends& a){return bare_a(step(B,a));};
        auto odd=finish(first);
        cout<<"odd "<<odd.size()<<endl;
        triple("covered B",odd,wrap(complete[B]));
        triple("covered A",odd,joint_a());
        auto shorter=finish(step(A,l));
        auto longer=finish(step(A,step(B,step(A,step(B,first)))));
        auto other=far(covered,leaves);
        auto extra=finish(step(A,step(B,step(A,merge(strong,other)))));
        auto rest=merge(merge(shorter,longer),extra);
        cout<<"extra "<<extra.size()<<endl;
        cout<<"three "<<shorter.size()<<" seven or more "<<longer.size()<<endl;
        triple("odd",odd,rest);
    }
};
}

#ifndef CHECK_EXPOSED_AXES
int main(){
    induction();
    exposed_axes::Exposed u;
    u.run();
}
#endif
