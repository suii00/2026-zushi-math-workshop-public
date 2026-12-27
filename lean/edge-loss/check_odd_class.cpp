// OddClass.md. A side of an odd cycle has three possible ends.
// Its tables are compared simultaneously for all three choices.
#define CHECK_PAIRED_ROOTS
#include "check_triangle_cover.cpp"
#include <tuple>

namespace odd_class {
using namespace triangle_cover;
using Side=array<int,3>;

struct Verify:Check{
    vector<Side> sides;
    map<Kids,int> saved[2];
    set<tuple<Side,Side,Kids>> checked;
    map<int,bool> regular;
    Side start;

    Verify(){
        offer(K,B,{});
        need(L,B,pool[K],{{}});
        start={-1,pool[K][0],pool[L][0]};
    }
    int make(int q,const Kids& g){
        auto& m=saved[q];
        if(!m.count(g))m[g]=save(g.empty()?raw(q,g):lift(q,g));
        return m.at(g);
    }
    static bool covers(Side a,Side b){
        for(int i=0;i<3;i++)if(!T[a[i]].above(T[b[i]]))return false;
        return true;
    }
    // Extend from the pair toward the entry by A, then by B.
    // The ordinary children at A are the same in all three cuts.
    void extend(Side a,const Kids& t){
        Side b;
        for(int i=0;i<3;i++){
            int j=make(A,a[i]<0?t:first(a[i],t));
            b[i]=make(B,{j});
        }
        for(Side q:sides)if(covers(b,q))return;
        erase_if(sides,[&](Side q){return covers(q,b);});
        sides.push_back(b);
    }
    bool ordinary(int i){
        if(!regular.count(i))
            regular[i]=any_of(pool[B].begin(),pool[B].end(),
                              [&](int j){return T[i].above(T[j]);});
        return regular.at(i);
    }
    static Kids children(Side a,Side b,int i,Kids g){
        if(a[i]>=0)g=first(a[i],g);
        if(b[2-i]>=0)g=first(b[2-i],g);
        return g;
    }
    void combine(Side a,Side b,const Kids& t){
        // The end with zero vertices of the pair can always be
        // treated as an ordinary B child, or is absent.
        if(ordinary(a[2])||ordinary(b[2])||
           (ordinary(a[1])&&ordinary(b[1])))return;
        if(!checked.emplace(a,b,t).second)return;
        Table z(A);
        for(int i:{0,2,1}){
            auto g=children(a,b,i,t);
            plus_table(z,lift(A,g,&pool[A]),0);
            for(int j:pool[A])if(z.above(T[j]))return;
        }
        common_target::retain(pool[A],z);
    }
    void close(){
        for(int turn=1;;turn++){
            auto old=T.size();
            auto before=sides;
            auto w=reduce(pool[B]),v=reduce(pool[A]);
            for(auto& t:w.alone){
                offer(A,A,t);
            }
            need(B,B,pool[A],v.extra);
            need(A,A,{triangle},w.extra);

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
                    <<" sizes";
                for(int k:{A,B})cout<<" "<<pool[k].size();
                cout<<" sides "<<sides.size();
                for(int i:{2,1})
                    cout<<" "<<count_if(sides.begin(),sides.end(),
                                         [&](Side a){return ordinary(a[i]);});
                cout<<endl;
                break;
            }
        }
    }
    void roots(){
        int n=0,worst=100;
        auto w=reduce(pool[B]);
        for(Side b:sides)for(auto& t:w.extra){
            int best=none;
            for(int i=0;i<=2;i++)
                best=max(best,root_value(children(start,b,i,t)));
            ++n;
            worst=min(worst,best);
            check(best>=0);
        }
        cout<<"long cycle cases "<<n<<" min "<<worst<<endl;
        check_root(J,1);
    }
};
}

#ifndef CHECK_ODD_CLASS
int main(){
    odd_class::Verify v;
    v.close();
    v.roots();
}
#endif
