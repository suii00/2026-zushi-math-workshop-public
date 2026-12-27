// ConsecutiveMatches.md. At one end of the path, designate both
// endpoints of an exceptional edge. At the other end use one marker.
#define CHECK_END_MATCH
#include "check_end_match.cpp"

namespace consecutive_matches {
using namespace end_match;

// Same triangular projection as in check_all_two_gaps.cpp. The two
// edges to a shared target use a single sequence of lower letters.
struct Step {int top,bottom,value;};
vector<Step> triangle_records(){
    set<array<int,4>> seen;
    array<int,N> best;best.fill(none);
    auto rec=[&](auto&& self,int o,int a,int b,int visits)->void{
        if(a<0||b<0)return;
        visits|=3-o;
        if(!seen.insert({o,a,b,visits}).second)return;
        if(a&&visits==3){
            int f=!!(o&1)+!!(o&2);
            for(int i=0;i<=(o&1);i++)for(int j=0;j<=int(f>i);j++){
                int p=(a+i*W)*D+b+j*W;
                best[p]=max(best[p],-2*f+2*j);
            }
        }
        auto move=[&](int m,const string& up,const string& down){
            self(self,o^m,code(words[a]+up),code(words[b]+down),visits);
        };
        if(o&1){
            move(1,"S","");
            move(3,o&2?"U":"D","");
            move(1,"U","S");move(1,"D","R");
        }else move(1,"R","");
        for(int t:{1,2}){
            if(o&t){
                move(t,"","D");
                move(3,"",o&(3-t)?"R":"S");
            }else move(t,"","U");
        }
    };
    rec(rec,3,0,0,0);
    vector<Step> out;
    for(int i=0;i<N;i++)if(best[i]!=none)out.push_back({i/D,i%D,best[i]});
    return out;
}
Table shared(int z){
    check(!role(T[z].tag,0));
    static const auto steps=triangle_records();
    Table out(B);
    for(auto a:steps)for(auto b:steps){
        int c=T[z].cells[D*a.bottom+b.bottom];
        if(c==none)continue;
        int& r=out.cells[D*a.top+b.top];
        r=max(r,c+2*(a.value+b.value));
    }
    return out;
}

struct Pairs: CheckEnd {
    // Distinct designated branches use join(). With a shared branch
    // we can still use the far placement when ordinary children remain
    // at the near vertex. Otherwise take both possible placements.
    Ends seeds(){
        auto arm=join(B,anchors,marked);
        for(int i:full(marked))for(auto& t:ordinary[B])if(!t.empty())
            keep(arm,endpoint(B,prepend(i,t)));
        int pairs=0;
        for(int i:anchors)for(auto& t:ordinary[B]){
            auto y=side(prepend(i,t)),u=side(t);
            auto a=endpoint(B,{save(y.up)});reroot(a,y);
            auto b=endpoint(B,{i,save(u.up)});reroot(b,u,i);
            plus_table(a.up,b.up,0);plus_table(a.down,b.down,0);
            if(t.empty())plus_table(a.up,shared(i),0);
            keep(arm,a);
            ++pairs;
        }
        cout<<"triangle "<<triangle_records().size()<<" shared "<<pairs<<" seeds "<<arm.size()<<endl;
        return arm;
    }

    // A target with no ordinary children.
    Ends bare_a(const Ends& arm){
        Ends out;
        for(auto& y:arm){
            auto z=endpoint(A,{save(y.up)});
            reroot(z,y);
            keep(out,z);
        }
        return out;
    }

    void verify(){
        auto arm=seeds();
        auto first=extend(B,bare_a(arm));
        Ends left[2];
        for(int q:{A,B})left[q]=extend(q,extend(1-q,arm));
        auto u=extend(B,bare);
        for(string mode:{"path","fork"}){
            auto x=mode=="path"?extend(B,join(B,anchors,u)):join(B,full(marked),u);
            pair_test(mode+" three",first,bare_a(x),false);
            for(int p:{A,B}){
                auto right=extend(p,extend(1-p,x));
                for(int q:{A,B})if(q==B||p==B)
                    pair_test(mode+" four "+name(q)+name(p),left[q],right,p==q);
            }
        }
    }
};
}
#ifndef CHECK_CONSECUTIVE_MATCHES
int main(int argc,char** argv){
    if(argc==2&&string(argv[1])=="--triangle"){
        for(auto s:consecutive_matches::triangle_records())
            cout<<s.top<<" "<<s.bottom<<" "<<s.value<<"\n";
        return 0;
    }
    check(argc==1);
    induction();
    consecutive_matches::Pairs v;
    v.verify();
}
#endif
