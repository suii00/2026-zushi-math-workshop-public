// ManySpokes.md. A centre h and arbitrarily many incident
// exceptional pairs. All but one pair have designations at both ends.
#define CHECK_CONSECUTIVE_MATCHES
#include "check_consecutive_matches.cpp"

namespace many_spokes {
using namespace consecutive_matches;
using outer_join::Side;
struct Hub:Pairs {
    void run(){
        auto strong=seeds(),unmarked=extend(B,bare);
        auto all=full(strong),plain_arm=full(unmarked);
        Kids weak;
        for(int i:all)if(loop({i})<0)weak.push_back(i);
        int pairs=0;
        for(int i:weak)for(int j:weak)if(i<=j){
            check(loop({i,j})>=0);
            ++pairs;
        }
        cout<<"full "<<all.size()<<" unmarked "<<plain_arm.size()
            <<" remaining "<<weak.size()<<" pairs "<<pairs<<endl;

        // Matched centre. Set aside one strong arm and the
        // unmarked arm. At most one other arm need be retained.
        for(int q:{A,B}){
            Parts rem(ordinary[q],weak);
            Side centre(q,rem.kept,unmarked);
            pair_test("matched "+name(q),strong,centre.all,q==B);
        }

        // Isolated centre in H. Keep two or three strong arms.
        // If three remain, all three resist closure on their own.
        Ends two,three;
        for(int i:all)for(int k:plain_arm)
            keep(two,endpoint(A,{i,k}));
        for(int i:weak)for(int j:weak)if(i<=j)for(int k:plain_arm)
            keep(three,endpoint(A,{i,j,k}));
        pair_test("isolated two",strong,two,false);
        pair_test("isolated three",strong,three,false);
    }
};
}
int main(){
    induction();
    many_spokes::Hub v;
    v.run();
}
