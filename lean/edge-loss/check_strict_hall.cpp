// StrictHall.md. Contract classes and treat the tree leading to one
// selected cycle separately from the other branches of that class.
#define CHECK_ODD_CLASS
#include "check_odd_class.cpp"

namespace strict_hall {
using namespace odd_class;
struct Classes:Verify{
    static constexpr int lightA=C0,lightB=W0;
    Kids both(){
        return minimal(append(pool[B],pool[lightB]));
    }
    void saturate(){
        for(int turn=1;;turn++){
            auto old=T.size();
            auto before=sides;
            auto v=reduce(pool[A]),q=reduce(pool[B]);
            need(B,B,pool[A],v.extra);
            auto w=reduce(both());

            // Side branches of the class. A possible extra path
            // consists of the two vertices of one unselected pair.
            for(auto& t:w.alone)offer(lightA,A,t);
            need(lightA,A,{start[2]},w.extra);
            need(lightB,B,pool[lightA],{{}});

            // A single ordinary B child suffices to return to A.
            need(A,A,pool[B],w.extra);
            need(A,A,{triangle},w.extra);
            for(auto& t:q.alone)offer(A,A,t);

            // Same three cuts as in OddClass. In the shortcut in
            // combine, the side with zero endpoints may now be light.
            for(auto& t:w.alone)extend(start,t);
            for(Side a:before)for(auto& t:w.extra)extend(a,t);
            regular.clear();
            for(Side a:sides)for(auto& t:w.extra){
                combine(start,a,t);
                for(Side b:sides)if(a<=b)combine(a,b,t);
            }
            if(T.size()==old&&before==sides){
                size_t n=0;
                for(auto& s:seen)n+=s.size();
                cout<<"rounds "<<turn<<" branches "<<n<<" joins "<<checked.size()
                    <<" sizes "<<pool[A].size()<<" "<<pool[B].size()
                    <<" "<<pool[lightA].size()<<" "<<pool[lightB].size()
                    <<" sides "<<sides.size()<<endl;
                break;
            }
        }
    }
    int ordinary_root(Side b,const Kids& t){
        int d=none;
        for(int i=0;i<=2;i++)d=max(d,root_value(children(start,b,i,t)));
        return d;
    }
    void long_roots(const Sets& w){
        int first_pass=0,worst=100;
        vector<Side> failed;
        for(Side b:sides)for(auto& t:w.extra){
            int d=ordinary_root(b,t);
            ++first_pass;
            worst=min(worst,d);
            if(d<0){
                check(t.empty());
                failed.push_back(b);
            }
        }
        cout<<"long roots "<<first_pass<<" min "<<worst
            <<" unresolved "<<failed.size()<<endl;

        // Expand the first B of the long side before comparing that
        // side with its representatives. In the additional opening
        // cut the pair in the middle and put the hole on this B.
        int n=0,fallback=0,minimum=100;
        auto previous=sides;
        previous.push_back(start);
        for(Side a:previous)for(auto& t:a==start?w.alone:w.extra){
            Side b;
            int child=-1;
            for(int i=0;i<3;i++){
                int j=make(A,a[i]<0?t:first(a[i],t));
                b[i]=make(B,{j});
                if(i==1)child=j;
            }
            ++n;
            int d=ordinary_root(b,{});
            if(d<0){
                ++fallback;
                int h=make(A,{start[1]});
                d=go(B,{child,h},Root,true).gain();
            }
            check(d>=0);
            minimum=min(minimum,d);
        }
        cout<<"first B "<<n<<" new starts "<<fallback
            <<" min "<<minimum<<endl;
    }
    void short_roots(const Sets& w){
        int initial=pair_id(true),h=make(A,{triangle});
        int n=0,redo=0,restart=0,worst=100;
        auto test=[&](const Kids& t,int child){
            ++n;
            auto g=first(initial,t);
            int d=root_value(g);
            if(d<0&&g.size()>=2){
                ++redo;
                d=special(g);
            }
            if(d<0){
                check(child>=0);
                ++restart;
                d=go(B,{child,h},Root,true).gain();
            }
            check(d>=0);
            worst=min(worst,d);
        };
        for(auto& t:w.extra)if(t.size()!=1)test(t,-1);
        // With a single child, retain its kind before taking a
        // minimum over the union of the two B lists.
        for(int b:pool[B])test({b},-1);
        for(int a:pool[lightA])test({make(B,{a})},a);
        cout<<"triangle roots "<<n<<" special "<<redo
            <<" new starts "<<restart<<" min "<<worst<<endl;
    }
    void verify(){
        saturate();
        auto w=reduce(both());
        short_roots(w);
        long_roots(w);
    }
};
}

#ifndef CHECK_STRICT_HALL
int main(){
    strict_hall::Classes c;
    c.verify();
}
#endif
