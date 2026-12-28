// ExposedCore.md. Delete two chosen targets, take the union of
// tight sets, and reattach strict components through their Z side.
#define CHECK_ONE_MORE
#include "check_one_more.cpp"

namespace exposed_core {
using namespace one_more;

struct Marks:Hub{
    Kids marked_a,marked_b;
    // At an original point keep a marked child, an optional P and
    // any collection of other ordinary or marked branches.
    void add_target(const Kids& distinguished,const Lists& extra){
        for(int i:distinguished)for(auto& t:extra){
            auto g=first(i,t);
            common_target::retain(marked_a,lift(A,g));
            common_target::retain(marked_a,lift(A,first(start[2],g)));
        }
    }
    void close_marks(){
        auto free=minimal(append(pool[A],pool[lightA]));
        auto c=reduce(pool[entry]);
        // A mark may first occur at a subdivision with its own
        // target-side child and at least one outside entry C.
        for(int i:pool[entry])for(int j:free)for(auto& t:c.extra)
            common_target::retain(marked_b,lift(B,first(i,first(j,t))));
        int n=0;
        for(;;){
            ++n;
            auto a=marked_a,b=marked_b;
            for(int i:a)for(auto& t:c.extra)
                common_target::retain(marked_b,lift(B,first(i,t)));
            auto possible=minimal(append(pool[entry],marked_b));
            auto w=reduce(minimal(append(both(),possible)));
            add_target(possible,w.extra);
            if(a==marked_a&&b==marked_b)break;
        }
        cout<<"marks "<<n<<" rounds A "<<marked_a.size()
            <<" B "<<marked_b.size()<<endl;
    }
    void starts(){
        auto list=minimal(append(marked_a,append(pool[A],pool[lightA])));
        test("one marked tree",marked_a,list);
        // The distinguished pair may also have pendant balanced
        // components. Orient it with a nonempty list at the initial hole.
        auto c=reduce(pendants);
        Kids rear;
        for(int i:list)for(auto& t:c.extra)
            common_target::retain(rear,lift(B,first(i,t)));
        int n=0,low=100;
        for(int i:list)for(int j:rear)for(auto& t:c.alone)if(!t.empty()){
            int d=root(first(i,first(j,t)));
            check(d>=0);
            ++n;
            low=min(low,d);
        }
        check(n>0);
        cout<<"with pendants "<<list.size()<<" "<<rear.size()
            <<" cases "<<n<<" min "<<low<<endl;
    }
    void verify_marks(){
        run();
        leaves();
        close_marks();
        starts();
    }
};
}

int main(){
    exposed_core::Marks solver;
    solver.verify_marks();
}
