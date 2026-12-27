// TwoMatchedArms.md. Two matched connectors on each side of xy.
#define CHECK_CONSECUTIVE_MATCHES
#include "check_consecutive_matches.cpp"

namespace two_matched_arms {
using namespace consecutive_matches;
struct Two: Pairs {
    void run(){
        auto base=seeds();
        Ends arm[2],point[2];
        for(int q:{A,B}){
            arm[q]=extend(q,extend(1-q,base));
            point[q]=extend(B,arm[q]);
        }
        for(int q:{A,B})for(int p:{A,B})if(q<=p)
            pair_test("path "+name(q)+name(p),point[q],point[p],true);
        for(int q:{A,B}){
            auto left=join(B,full(marked),arm[q]);
            for(int p:{A,B})if(q<=p)
                pair_test("fork "+name(q)+name(p),left,arm[p],p==B);
        }
    }
};
}
int main(){
    induction();
    two_matched_arms::Two v;
    v.run();
}
