// ThreeConnectors.md. Three leaves in the contracted tree. The other
// vertices in order are a-b-c where ab is a matching edge, and c
// can have an external mate or be uncovered.
#define CHECK_INTERNAL_SPLIT
#include "check_internal_split.cpp"

namespace three_connectors {
using namespace internal_split;
using outer_join::ListsWithArm;
using outer_join::Side;

struct Three: Internal {
    void run(){
        auto base=seeds(),t=extend(B,bare),m=extend(B,marked),u=uncovered();
        Ends z[2],arm[2];
        for(int q:{A,B}){
            z[q]=external(q,full(base),{&base});
            arm[q]=extend(q,base);
        }
        // Contacts (r,a), (x,c), (u,c). Cut cb. First close
        // ordinary children with the designated arm x, then with u.
        for(int q:{A,B}){
            ListsWithArm first(ordinary[q],m);
            Side centre(q,first.kept,t);
            for(int j:{A,B})if(q==B||j==B)
                pair_test("one "+name(q)+name(j),centre.all,extend(j,arm[1-j]),q==j);
        }
        // Contacts (r,c), (x,a), (u,a). Cut ab.
        for(int q:{A,B}){
            auto l=join(q,full(m),t);
            for(int j:{A,B})if(q==A||j==B)
                pair_test("two "+name(q)+name(j),l,extend(1-q,z[j]),false);
            if(q==A)pair_test("two AU",l,extend(B,u),false);
        }
        // Contacts (r,a), (x,b), (u,c). Cut bc.
        for(int q:{A,B}){
            auto l=join(1-q,full(arm[q]),t);
            for(int j:{A,B})if(q==j)
                pair_test("three "+name(q)+name(j),l,z[j],false);
            if(q==A)pair_test("three AU",l,u,false);
        }
        auto weak=join(B,full(extend(A,t)),t);
        pair_test("three AB",weak,z[B],true);
    }
};
}
int main(){
    induction();
    three_connectors::Three v;
    v.run();
}
