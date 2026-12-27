// FourConnectors.md. The contracted tree has three leaves and
// the remaining four vertices form a-b-c-d in this order.
// E = one external partner, M = a matching edge on this path.
#define CHECK_THREE_PLUS_ONE
#include "check_three_plus_one.cpp"

namespace four_connectors {
using namespace three_plus_one;
using outer_join::Side;
using outer_join::ListsWithArm;
struct Stars: Three {
    Ends un,far,strong;
    Arms e,m,h,prev;
    void prepare_arms(){
        strong=seeds();
        un=extend(B,bare);
        far=extend(B,marked);
        e=outside_pair(strong);
        for(int q:{A,B}){
            m[q]=extend(q,extend(1-q,strong));
            h[q]=inner(q,e);
            auto ee=outer(q,e);
            prev[q]=unite(q,ee,m[q]);
            cout<<"ending "<<name(q)<<" M "<<m[q].size()<<" EM first "<<h[q].size()
                <<" EE "<<ee.size()<<" M or EE "<<prev[q].size()<<endl;
        }
    }
    // Attachment at a, d, d. The two arms at d have one
    // designated neighbour in total. Allow the cut to move to bc.
    void one(){
        Arms em,l;
        for(int p:{A,B}){
            em[p]=extend(p,h[1-p]);
            l[p]=unite(p,outer(p,m),em[p]);
        }
        for(int q:{A,B}){
            ListsWithArm first(ordinary[q],un);
            Side d(q,first.kept,far);
            if(q==B){
                pair_test("one AB",l[A],d.refine(l[A]),false);
                pair_test("one BB",l[B],d.all,true);
            }else{
                pair_test("one EM BA",em[B],d.all,false);
                auto c=external(B,full(d.all),{&d.all});
                for(int p:{A,B})pair_test("one MEE "+name(p),m[p],c,p==B);
            }
            auto centre=join(q,full(far),un);
            pair_test("one end "+name(q),inner(1-q,prev),centre,false);
        }
    }
    // Attachment at a, c, d. Cut bc for ab,bc, and cut cd for
    // cd and ab,cd. Use both designations on the outer pairs.
    void two(){
        for(int q:{A,B})for(int j:{A,B})if(q==B||j==B){
            string id=name(q)+name(j);
            ListsWithArm first(ordinary[q],un);
            Side c(q,first.kept,e[j]);
            pair_test("two MEE "+id,m[1-q],c.refine(m[1-q]),false);
            if(q==B)pair_test("two MEE BB "+id,m[B],c.all,true);
            pair_test("two EME "+id,h[1-q],join(q,full(un),e[j]),false);
        }
        for(int q:{A,B})for(int j:{A,B})if(q==B||j==B)
            pair_test("two end "+name(j)+name(q),join(q,full(un),prev[j]),
                      extend(1-q,strong),false);
    }
};
}
int main(){
    induction();
    four_connectors::Stars v;
    v.prepare_arms();
    v.one();
    v.two();
}
