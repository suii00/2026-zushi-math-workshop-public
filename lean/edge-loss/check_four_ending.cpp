// FourEnding.md. The last two pairs are adjacent. The only
// interior matching edge is ab or bc on the four-point arm.
#define CHECK_THREE_PLUS_ONE
#include "check_three_plus_one.cpp"

namespace four_ending {
using namespace three_plus_one;
struct Ending: Three {
    void run(){
        auto base=seeds();
        auto left=three(base,outside_pair(base),false);
        auto u=extend(B,bare);
        for(string mode:{"path","fork"}){
            auto x=mode=="path"?extend(B,join(B,anchors,u)):join(B,full(marked),u);
            for(int q:{A,B}){
                auto d=external(q,full(x),{&x});
                for(int p:{A,B}){
                    if(p==A&&q==A)continue;
                    string label=mode+" "+name(p)+name(q);
                    if(mode=="path"&&p==A){
                        // Cut dx, with no cross reservation.
                        auto arm=external(B,full(left[A]),{&left[A]});
                        pair_test(label+" dx",arm,x,true);
                    }else pair_test(label+" cd",left[p],d,p==q);
                }
            }
        }
    }
};
}
int main(){
    induction();
    four_ending::Ending v;
    v.run();
}
