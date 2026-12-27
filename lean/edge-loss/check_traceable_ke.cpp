// TraceableKE.md. Each pair may be used at the neighbour of
// its first end or at that of its second end. Both policies use
// the same independent set on the path.
#define CHECK_ODD_CLASS
#include "check_odd_class.cpp"

namespace traceable_ke {
using namespace odd_class;
using Pair=array<int,2>;
using States=vector<Pair>;

struct Paths:Verify{
    States arms[2];
    map<Kids,int> outside;

    static bool above(Pair i,Pair j){
        return T[i[0]].above(T[j[0]])&&T[i[1]].above(T[j[1]]);
    }
    static void keep(States& p,Pair i){
        for(auto j:p)if(above(i,j))return;
        erase_if(p,[&](Pair j){return above(j,i);});
        p.push_back(i);
    }

    // f=0: no pair. f=1,2: an end in one of the two policies.
    // f=3: both ends are adjacent, so use a triangle in either.
    Kids mark(Kids g,int f,int k){
        if(f==3)return first(triangle,g);
        return (f>>k&1)?first(start[2],g):g;
    }
    Pair extend(Pair p,int f,int q){
        check(q==A||!f);
        Pair r;
        for(int k:{0,1}){
            Kids g=p[k]<0?Kids{}:Kids{p[k]};
            r[k]=make(q,mark(g,f,k));
        }
        return r;
    }
    Pair tip(int f){
        return extend({-1,-1},f,A);
    }
    void close(){
        for(int f=0;f<4;f++)keep(arms[A],tip(f));
        for(int round=1;;round++){
            auto old=arms[A];
            for(auto i:arms[A])keep(arms[B],extend(i,0,B));
            for(auto i:arms[B])for(int f=0;f<4;f++)
                keep(arms[A],extend(i,f,A));
            if(arms[A]==old){
                cout<<"rounds "<<round<<" A "<<arms[A].size()
                    <<" B "<<arms[B].size()<<endl;
                return;
            }
        }
    }
    int at_b(const Kids& g){
        if(!outside.count(g))outside[g]=go(B,g,Root,true).gain();
        return outside.at(g);
    }

    // Left end A, right end A. Start at one of the first two.
    void odd(){
        int n=0,worst=100;
        for(int f=0;f<4;f++)for(auto j:arms[A]){
            auto i=tip(f);
            int d=none;
            for(int k:{0,1}){
                d=max(d,at_b({i[k],j[k]}));
                d=max(d,root_value(mark({make(B,{j[k]})},f,k)));
            }
            check(d>=0);
            ++n;
            worst=min(worst,d);
        }
        cout<<"odd "<<n<<" min "<<worst<<endl;
    }
    // Left end B, right end A. Start at one of the first three.
    void alternating(){
        int n=0,worst=100,third=0;
        for(int f=0;f<4;f++)for(auto j:arms[A]){
            auto i=extend(extend(j,0,B),f,A);
            int d=none;
            for(int k:{0,1}){
                d=max(d,at_b({i[k]}));
                auto g=mark({start[1],make(B,{j[k]})},f,k);
                d=max(d,root_value(g));
            }
            if(d<0){
                ++third;
                for(int k:{0,1}){
                    auto g=mark({start[1]},f,k);
                    d=max(d,at_b({make(A,g),j[k]}));
                }
            }
            check(d>=0);
            ++n;
            worst=min(worst,d);
        }
        cout<<"alternating "<<n<<" third "<<third<<" min "<<worst<<endl;
    }
    // A single BB in the middle. If an A arm is forced to be a
    // leaf, the initial hole may be moved to that leaf.
    void doubled(){
        int n=0,worst=100,retry=0;
        for(auto i:arms[A])for(auto j:arms[A])if(i<=j){
            int d=none;
            for(int k:{0,1}){
                d=max(d,at_b({i[k],make(B,{j[k]})}));
                d=max(d,at_b({j[k],make(B,{i[k]})}));
            }
            if(d<0){
                ++retry;
                for(int k:{0,1})for(Pair a:{Pair{i[k],j[k]},Pair{j[k],i[k]}}){
                    if(T[a[0]].cells[0]==none)continue;
                    d=max(d,root_value({make(B,{make(B,{a[1]})})}));
                }
            }
            check(d>=0);
            ++n;
            worst=min(worst,d);
        }
        cout<<"doubled "<<n<<" retry "<<retry<<" min "<<worst<<endl;
    }

    void run(){
        close();
        odd();
        alternating();
        doubled();
    }
};
}

#ifndef CHECK_TRACEABLE_KE
int main(){
    traceable_ke::Paths solver;
    solver.run();
}
#endif
