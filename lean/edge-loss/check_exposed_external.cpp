// ExposedExternal.md. The opposite arm ends with a matching
// partner outside of the displayed path.
#define CHECK_PIVOT_ARM_SWEEP
#include "check_pivot_arm_sweep.cpp"

namespace exposed_external {
using namespace pivot_arm_sweep;

struct Work:Pivot {
    void fork(const string& label,const Ends& a,const Ends& odd){
        auto h=full(a),m=full(bare);
        Kids ids;
        int total=0;
        for(int i:h)for(int j:m)for(auto& t:ordinary[B]){
            ++total;
            adds(ids,B,prepend(i,prepend(j,t)));
        }
        int bad=0;
        for(int i:ids){
            auto x=blank(i);
            for(auto& y:odd)bad+=!fits(x,y);
        }
        cout<<label<<" inputs "<<total<<" full "<<ids.size()<<" bad "<<bad<<endl;
        check(!bad&&total>0&&!odd.empty());
    }
    // The incoming list contains two end colours. In the two calls
    // with a B parent, an A child may use a weaker B representative
    // (reservations forbidden), but a B child must stay B.
    static void roles(const Ends& pre){
        auto ids=full(pre);
        for(auto& y:pre)check(any_of(ids.begin(),ids.end(),[&](int i){
            return (y.up.tag==A||T[i].tag==B)&&y.up.above(T[i]);
        }));
        cout<<"prefix colours "<<pre.size()<<" covered by "<<ids.size()<<endl;
    }
    void run(bool only_roles){
        auto l=seeds();
        init();
        solve(l);
        if(only_roles){roles(wrap(incoming(B)));return;}
        auto odd=bare_a(step(B,cyc(l)));
        auto pre=wrap(incoming(B));
        auto a=join(A,mate[A],wrap(complete[B]));
        auto b=join(B,mate[B],pre);
        cout<<"odd "<<odd.size()<<" EA "<<a.size()<<" EB "<<b.size()<<endl;
        fork("fork EA",a,odd);
        fork("fork EB",b,odd);
        auto x=extend_one(B,odd);
        marked_cut("EA at y",a,x);
        marked_cut("EA at x",odd,extend_one(B,a));
        auto keep_b=ordinary[B];
        ordinary[B]=ordinary[A];
        test_cut("EA neither",extend_one(B,odd),extend_one(B,a));
        ordinary[B]=keep_b;
        marked_cut("EB at y",b,x);

        // y is adjacent to the external partner of the last B.
        // Reattach that partner directly to y.
        auto tail=extend_one(B,pre);
        anchors=mate[B];
        marked_cut("EB moved",tail,x);
        roles(pre);
    }
};
}

#ifndef CHECK_EXPOSED_EXTERNAL
int main(int argc,char** argv){
    check(argc==1||(argc==2&&string(argv[1])=="--roles"));
    induction();
    exposed_external::Work u;
    u.run(argc==2);
}
#endif
