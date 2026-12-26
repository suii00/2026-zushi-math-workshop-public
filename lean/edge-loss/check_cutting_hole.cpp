// A prescribed vacancy whose deletion leaves at least two nontrivial components.
// See CuttingHole.md. Rebuild the branch tables used in ForkThird.md.
#define CHECK_FORK
#define CHECK_FIXED_HOLE
#include "check_active.cpp"

using Set=vector<int>;
bool leaf(int i){return T[i].cells[1]!=none;}
Set minimize(Set in){
    Set v;
    for(int i:in){
        auto similar=[&](int j){return role(T[j].tag,0)==role(T[i].tag,0)&&leaf(i)==leaf(j);};
        if(any_of(v.begin(),v.end(),[&](int j){return similar(j)&&T[i].above(T[j]);}))continue;
        erase_if(v,[&](int j){return similar(j)&&T[j].above(T[i]);});
        v.push_back(i);
    }
    return v;
}
struct Audit{
    int q,limit;
    long long count[6]{},hard=0,easy=0,extra=0;
    vector<int> p,r,u,e;
    map<Set,int> seen;
    int root(Set x){
        sort(x.begin(),x.end());
        if(!seen.count(x))seen[x]=go(q,x,Root).gain();
        return seen.at(x);
    }
    // Store the reversed pair of words at the child. When a matched pair
    // can be reserved the +2 on the parent must be used only once per play.
    explicit Audit(int t,int target=-3):q(t),limit(target){
        for(auto& a:T){
            auto g=[&](int i,int j){return a.cells[i*D+j];};
            check(g(code("S"),code("UR"))==g(code("UR"),code("S")));
            p.push_back(g(code("S"),code("UR")));
            r.push_back(g(code("URUR"),code("S")));
            int v=g(code("S"),code("U")),w=g(0,code("S"));
            if(!role(q,0)&&role(a.tag,0))w=max(w,g(W,code("S"))+6);
            if(role(q,0)&&!role(a.tag,0))v=max(v,g(code("S"),code("U")+W)+6);
            u.push_back(v+(role(q,0)?-6:3));
            e.push_back(w);
        }
    }
    // The explicit pairs of root schedules in CuttingHole.md.
    // Each slot uses one score from the same child in both plays.
    bool quick(const Set& x){
        int n=x.size(),base=limit+charge(q);
        if(n==2)return p[x[0]]+p[x[1]]>=base;
        if(n==3){
            if(leaf(x[0]))return false;
            for(int i=0;i<3;++i){
                int a=x[i],b=x[(i+1)%3],c=x[(i+2)%3];
                if(r[a]+max(p[b]+u[c],p[c]+u[b])>=base)return true;
            }
        }
        if(n==4&&leaf(x[0])){
            int a=x[1],b=x[2],c=x[3];
            return e[x[0]]+max({p[a]+p[b]+r[c],p[a]+p[c]+r[b],p[b]+p[c]+r[a]})>=base;
        }
        return false;
    }
    int test(Set x){
        int n=x.size(),best=none;
        if(quick(x)){++easy;return limit;}
        for(int m=1;m<(1<<n)-1;++m){
            Set a,b;
            for(int i=0;i<n;i++)(m>>i&1?a:b).push_back(x[i]);
            if(a.size()>3||b.size()>2)continue;
            auto c=loop(a);if(c==none)continue;
            int t=root(b);if(t!=none)best=max(best,c+t);
            if(best>=limit)return best;
        }
        ++hard;
        if(n<=3)best=max(best,go(q,x,Root).gain());
        return best;
    }
    void check_set(Set x){
        int v=test(x);
        ++count[x.size()];
        check(v>=limit);
    }
    void run(Set o,Set anchors,bool second=false){
        Set other;
        for(int i:o){
            if(leaf(i)){check(loop({i})>=0);continue;}
            other.push_back(i);
        }
        other=minimize(other);
        anchors=minimize(anchors);
        if(q==Rt)anchors.push_back(-1);
        Set neg;
        for(int i:other)if(loop({i})<0)neg.push_back(i);
        cout<<"start "<<name(q)<<" limit "<<limit<<" loose "<<other.size()
            <<" negative "<<neg.size()<<" anchors "<<anchors.size()<<endl;
        // A triple with no removable proper part can itself be removed.
        for(int i:neg)for(int j:neg)if(i<=j&&loop({i,j})<0)for(int k:neg)
            if(j<=k&&loop({i,k})<0&&loop({j,k})<0)check(loop({i,j,k})>=0);
        // Preserve d nonleaf siblings in addition to any anchor.
        // With d+1 left, all singles are negative. With d+2, so are all pairs.
        for(int a:anchors){
            int d=a<0||leaf(a)?2:1;
            if(second&&d==1&&any_of(other.begin(),other.end(),[&](int i){return test({a,i})<limit;})){
                d=2;
                ++extra;
            }
            for(int n=d;n<=d+2;n++){
                Set z;
                auto &kids=n==d?other:neg;
                auto f=[&](auto &&self,int rem,int start)->void{
                    if(rem==0){
                        auto x=z;
                        if(a>=0)x.insert(x.begin(),a);
                        check_set(x);return;
                    }
                    for(int j=start;j<int(kids.size());j++){
                        if(n==d+2&&any_of(z.begin(),z.end(),[&](int i){return loop({i,kids[j]})>=0;}))continue;
                        z.push_back(kids[j]);self(self,rem-1,j);z.pop_back();
                    }
                };
                f(f,n,0);
            }
        }
        cout<<"root "<<name(q)<<" sets";
        for(auto c:count)cout<<" "<<c;
        cout<<" quick "<<easy<<" hard "<<hard<<" extra "<<extra<<endl;
    }
};
int main(){
    for(int i=0;i<=5;++i)stage(i);
    Audit(Rt).run(collect({Ds}),{});
    Audit(A).run(collect({Z,Zm,Zr,K}),collect({L,Lm,Lr}),true);
    Audit(A,-5).run(collect({Z,Zm,Zr,K}),collect({Y,Ym,Yr}));
    Audit(A).run(collect({Z,Zm,Zr,K}),collect({Y,Ym,Yr}),true);
    Audit(B).run(collect({A,B,M,Bm,Ar,Br}),collect({J,Jm,Jr,Q,Qm,Qr}));
}
