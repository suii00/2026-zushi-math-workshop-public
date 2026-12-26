// AdjacentCut.md. Rebuild the tables and test a vacancy one edge from
// a vertex separating the remaining graph. No cached table files.
#define CHECK_FORK
#define CHECK_FIXED_HOLE
#include "check_active.cpp"

namespace {
using Set=vector<int>;
enum Case { Leaf, Plain, WithLeaf };
using Values=array<int,3>;
int lid;
Values solve(const Set& x){
    const auto t=go(B,x,Branch,true);
    Values best{none,none,none};
    for(int c:{Leaf,Plain,WithLeaf}){
        // The centre is always outside. A leaf vacancy is a target.
        const auto& list=scripts(c==WithLeaf?2:1,Root)[c==Leaf?0:1];
        for(auto& a:list)for(auto& b:list){
            if(c!=Leaf&&(a.child[0]>=W||b.child[0]>=W))continue;
            int z=t.cells[b.child[0]*D+a.child[0]];
            if(c==WithLeaf)z+=T[lid].cells[b.child[1]*D+a.child[1]];
            z+=3*(a.value+b.value)-2;
            if(z>=-20)best[c]=max(best[c],z);
        }
    }
    return best;
}
void add_part(Values& best,int g,const Values& rest){
    if(g==none)return;
    for(int c:{Leaf,Plain,WithLeaf})if(rest[c]!=none)
        best[c]=max(best[c],g+rest[c]);
}
bool singleton(int i){return T[i].cells[1]!=none;}

// Three children. Each row lists their words and the contribution at
// the upper two vertices, before the common charge of two.
using Row=array<int,4>;
vector<Row> choices(bool target){
    vector<Row> out;
    for(auto a:vector<Row>{
            {code("S"),code("S"),code("UR"),target?3:-6},
            {code("UR"),code("UR"),code("SS"),0},
            {code("S"),code("S"),code("URUR"),0},
            {code("S"),code("SR"),code("URU"),0}}){
        sort(a.begin(),a.begin()+3);
        do{out.push_back(a);}while(next_permutation(a.begin(),a.begin()+3));
    }
    return out;
}
bool quick(int i,int j,int k,const vector<Row>& ways,int goal){
    for(auto& a:ways)for(auto& b:ways){
        int z=T[i].cells[b[0]*D+a[0]]+T[j].cells[b[1]*D+a[1]]
             +T[k].cells[b[2]*D+a[2]]-2+a[3]+b[3];
        if(z>=goal)return true;
    }
    return false;
}
int four(int i,int j,int k,int l){
    // First: SS, URS, UR, UR. Second exchanges the first and last pairs.
    auto cell=[](int t,string a,string b){
        return T[t].cells[code(b)*D+code(a)];
    };
    return cell(i,"SS","UR")+cell(j,"URS","UR")
          +cell(k,"UR","SS")+cell(l,"UR","URS")-2;
}

void run(){
    auto all=collect({A,B});
    lid=save(go(Rt,{}));
    vector<Values> one(T.size());
    Set neg;
    for(int i:all){
        one[i]=solve({i});
        if(loop({i})<0){check(!singleton(i));neg.push_back(i);}
    }
    Values least{100,100,100};
    int pairs=0,triples_checked=0,fours=0,exceptions=0,full=0;
    for(int i:all)for(int j:all)if(i<=j){
        ++pairs;
        auto w=solve({i,j});
        add_part(w,loop({i}),one[j]);
        add_part(w,loop({j}),one[i]);
        bool a=singleton(i),b=singleton(j);
        check(w[Leaf]>=-3);
        if(a&&b){
            check(w[WithLeaf]>=-17);
            continue; // Plain with only trivial components is treated by hand.
        }
        check(w[Plain]>=-8);
        if(w[Plain]<-7){check(a||b);++exceptions;}
        check(w[WithLeaf]>=-7);
        for(int c:{Leaf,Plain,WithLeaf})least[c]=min(least[c],w[c]);
    }
    cout<<"pairs "<<pairs<<" minima except two singletons";
    for(int v:least)cout<<" "<<v;
    cout<<" plain exceptions "<<exceptions<<endl;

    auto first=choices(true),second=choices(false);
    for(int i:neg)for(int j:neg)if(i<=j)for(int k:neg)if(j<=k){
        ++triples_checked;
        if(quick(i,j,k,first,-3)&&quick(i,j,k,second,-7))continue;
        Values w{none,none,none};
        add_part(w,loop({i,j}),one[k]);
        add_part(w,loop({j,k}),one[i]);
        add_part(w,loop({k,i}),one[j]);
        if(w[Leaf]<-3||w[Plain]<-7){
            ++full;
            add_part(w,0,solve({i,j,k}));
        }
        check(w[Leaf]>=-3&&w[Plain]>=-7);
    }
    // A pair of negative singles with a negative joint loop can only
    // remain among four children if every other pair is negative too.
    for(int i:neg)for(int j:neg)if(i<=j&&loop({i,j})<0)
        for(int k:neg)if(j<=k&&loop({i,k})<0&&loop({j,k})<0){
            check(loop({i,j,k})>=0);
            for(int l:neg)if(l>=k&&loop({i,l})<0&&loop({j,l})<0&&loop({k,l})<0){
                ++fours;
                int g=four(i,j,k,l);
                Values w{g,g,g};
                Set v{i,j,k,l};
                for(int mask=1;mask<15;++mask){
                    Set a,b;
                    for(int r=0;r<4;++r)(mask>>r&1?a:b).push_back(v[r]);
                    int d=loop(a);
                    if(d!=none)add_part(w,d,solve(b));
                }
                check(w[Leaf]>=-3&&w[Plain]>=-7);
            }
        }
    cout<<"negative "<<neg.size()<<" triples "<<triples_checked
        <<" full "<<full<<" fours "<<fours<<endl;
}
}
int main(){
    for(int i=0;i<=5;++i)stage(i);
    run();
}
