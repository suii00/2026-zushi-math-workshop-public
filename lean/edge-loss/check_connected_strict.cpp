// ConnectedStrict.md. A component of the incidence graph can also
// be entered at a vertex z outside the target, across a Z-Z edge.
#define CHECK_STRICT_HALL
#include "check_strict_hall.cpp"

namespace connected_strict {
using namespace strict_hall;
struct Connected:Classes{
    static constexpr int entry=E;
    vector<Side> middle;

    void branches(){
        // Seed the extra type with two compulsory children.
        auto second=minimal(append(pool[A],pool[lightA]));
        for(int i:pool[A])for(int j:second)offer(entry,B,{i,j});
        auto oldA=pool[A],oldB=pool[B],oldU=pool[lightA],oldC=pool[entry];
        auto c=reduce(pool[entry]),v=reduce(append(pool[A],pool[entry]));

        // Further children can be ordinary A or extra components.
        for(int i:pool[A])for(int j:second)for(auto& t:v.extra)
            offer(entry,B,first(i,first(j,t)));
        check(pool[entry]==oldC);
        need(B,B,pool[A],v.extra);
        check(pool[B]==oldB);
        need(lightB,B,pool[lightA],c.extra);

        auto w=reduce(both());
        for(auto& t:w.alone)offer(lightA,A,t);
        need(lightA,A,{start[2]},w.extra);
        need(A,A,pool[B],w.extra);
        need(A,A,{triangle},w.extra);
        check(pool[A]==oldA&&pool[lightA]==oldU);
        cout<<"entries "<<pool[entry].size()<<" light B "<<pool[lightB].size()
            <<" extra "<<v.extra.size()<<" "<<c.extra.size()<<" "<<w.extra.size()
            <<" entry cases "<<seen[entry].size()<<endl;
    }

    static void keep_side(vector<Side>& p,Side a){
        for(Side b:p)if(covers(a,b))return;
        erase_if(p,[&](Side b){return covers(b,a);});
        p.push_back(a);
    }
    Side outside(Side u,const Kids& t){
        Side b;
        for(int i=0;i<3;i++)b[i]=make(B,first(u[i],t));
        return b;
    }
    void cycles(const Sets& w,const Sets& c){
        // Compare triples after each individual vertex.
        set<Side> done,extended;
        int turn=0;
        for(;;){
            ++turn;
            auto old=sides,previous=sides;
            previous.push_back(start);
            for(Side a:previous)if(done.insert(a).second)
            for(auto& t:a==start?w.alone:w.extra){
                Side u;
                for(int i=0;i<3;i++)u[i]=make(A,a[i]<0?t:first(a[i],t));
                keep_side(middle,u);
            }
            for(Side u:middle)if(extended.insert(u).second)
                for(auto& t:c.extra)keep_side(sides,outside(u,t));
            if(old==sides)break;
        }
        auto oldA=pool[A];
        auto n=checked.size();
        regular.clear();
        for(Side a:sides)for(auto& t:w.extra){
            combine(start,a,t);
            for(Side b:sides)if(a<=b)combine(a,b,t);
        }
        check(pool[A]==oldA);
        cout<<"additional rounds "<<turn<<" sides "<<middle.size()<<" "
            <<sides.size()<<" new joins "<<checked.size()-n<<endl;
    }

    void starts(const Sets& w,const Sets& c){
        // The old check takes care of a single light B child if that
        // child has no extra components left. Check the other inputs.
        short_roots(w);
        int initial=pair_id(true);
        int n=0,worst=100;
        for(int u:pool[lightA])for(auto& t:c.extra)if(!t.empty()){
            auto g=Kids{initial,make(B,first(u,t))};
            int d=root_value(g);
            if(d<0)d=special(g);
            check(d>=0);
            ++n;
            worst=min(worst,d);
        }
        cout<<"extra triangles "<<n<<" min "<<worst<<endl;

        n=0;
        worst=100;
        for(Side b:sides)for(auto& t:w.extra)if(!t.empty()){
            int d=ordinary_root(b,t);
            check(d>=0);
            ++n;
            worst=min(worst,d);
        }
        cout<<"other children at root "<<n<<" min "<<worst<<endl;

        // No remaining other children at the root.
        n=0;
        worst=100;
        int retry=0;
        for(Side u:middle)for(auto& t:c.extra){
            int d=ordinary_root(outside(u,t),{});
            if(d<0){
                check(t.empty());
                ++retry;
                int h=make(A,{start[1]});
                d=go(B,{u[1],h},Root,true).gain();
            }
            check(d>=0);
            ++n;
            worst=min(worst,d);
        }
        cout<<"first B "<<n<<" new starts "<<retry<<" min "<<worst<<endl;
    }
    void run(){
        saturate();
        branches();
        auto w=reduce(both()),c=reduce(pool[entry]);
        cycles(w,c);
        starts(w,c);
    }
};
}

#ifndef CHECK_CONNECTED_STRICT
int main(){
    connected_strict::Connected v;
    v.run();
}
#endif
