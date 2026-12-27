// ThreeShortArms.md. The central point is joined to three connectors.
// Exactly one is its matching partner. Cut at one of the other two.
#define CHECK_INTERNAL_SPLIT
#include "check_internal_split.cpp"

namespace three_short_arms {
using namespace internal_split;

struct ThreeShort: Internal {
    void run(){
        auto base=seeds();
        Ends z[3];
        for(int q:{A,B})z[q]=external(q,full(base),{&base});
        z[2]=uncovered();
        const string code="ABU";
        // Centre in the target. Both nonpartners must be outside.
        auto x=join(A,full(extend(B,base)),z[B]);
        pair_test("ABB",x,z[B],false);
        // Centre outside. Use symmetry between the nonpartners.
        auto a=full(extend(A,base));
        for(int i:{2,1,0}){
            auto w=join(B,a,z[i]);
            for(int j=0;j<=i;j++)
                pair_test(string("B")+code[i]+code[j],w,z[j],j==B);
        }
    }
};
}
int main(){
    induction();
    three_short_arms::ThreeShort v;
    v.run();
}
