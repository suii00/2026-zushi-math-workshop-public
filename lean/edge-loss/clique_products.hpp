#pragma once
// For groups of inputs with a common bit and singleton status, a componentwise
// minimum is enough to certify a whole rectangle. See CliqueProducts.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "clique_boundary.hpp"

namespace {
bool nontrivial(const Profile &z) {return z.v[0]==missing;}
int kind(const Profile &z) {return nontrivial(z)?z.t:2;}

Profile rounded(Profile z,int r) {
    for (int i=0;i<N;++i) if (z.v[i]!=missing)
        z.v[i]+=((i<S?r:2*r)-z.v[i]+1000)%5;
    for (int i=0;i<S;i+=2) z.v[i]=max(z.v[i],z.v[i+1]);
    z.normalize();
    return z;
}

int weight(int v) {return max(v,-10);}
void order(Family &rows) {
    auto score=[](const Profile &x) {
        int sum=0;
        for (int i=0;i<S;++i) sum+=weight(x.v[i]);
        return sum;
    };
    sort(rows.begin(),rows.end(),[&](const auto &x,const auto &y) {
        int a=score(x),b=score(y);
        return a!=b?a<b:tie(x.t,x.v)<tie(y.t,y.v);
    });
}

struct Groups {
    struct Node {
        Profile low;
        int size,left=-1,right=-1;
    };
    vector<Node> nodes;
    int roots[3];
    int build(Family &v,int l,int r) {
        if (l==r) return -1;
        int id=nodes.size();
        nodes.push_back({v[l],r-l});
        if (l+1==r) return id;
        int split=0;
        int64_t best=-1;
        for (int j=0;j<N;++j) {
            int64_t sum=0,squares=0;
            int &low=nodes[id].low.v[j];
            for (int i=l;i<r;++i) {
                low=min(low,v[i].v[j]);
                int h=weight(v[i].v[j]);
                sum+=h;
                squares+=h*h;
            }
            int64_t variance=squares*(r-l)-sum*sum;
            if (j<S && variance>best) best=variance,split=j;
        }
        int m=(l+r)/2;
        nth_element(v.begin()+l,v.begin()+m,v.begin()+r,[&](const auto &x,const auto &y) {
            return x.v[split]<y.v[split];
        });
        int a=build(v,l,m),b=build(v,m,r);
        nodes[id].left=a;
        nodes[id].right=b;
        return id;
    }
    explicit Groups(const Family &h) {
        for (int i=0;i<3;++i) {
            Family v;
            for (const auto &z:h) if (kind(z)==i) v.push_back(z);
            roots[i]=build(v,0,v.size());
        }
    }
};

struct Test {
    const Family &rows;
    bool fixed;
    Family more;
    size_t pairs=0;
    Test(const Family &h,bool verify) : rows(h),fixed(verify) {}
    bool covered(const Profile &z) const {
        return covers(rows,z) || covers(more,z);
    }
    void accept(const Profile &z) {
        if (covered(z)) return;
        for (int r=0;r<5;++r) {
            auto u=rounded(z,r);
            if (covered(u)) continue;
            assert(!fixed);
            add_ac(more,u);
        }
    }
    template<class Product,class Goal>
    void visit(const Groups &a,const Groups &b,int i,int j,Product &prod,Goal &goal) {
        if (i<0 || j<0) return;
        const auto &u=a.nodes[i],&v=b.nodes[j];
        Profile z=prod(u.low,v.low);
        if (u.size==1 && v.size==1) {
            assert(goal(u.low,v.low,z));
            accept(z);
            ++pairs;
        } else if (goal(u.low,v.low,z) && covered(z)) {
            pairs+=size_t(u.size)*v.size;
        } else if (u.size>=v.size) {
            visit(a,b,u.left,j,prod,goal);
            visit(a,b,u.right,j,prod,goal);
        } else {
            visit(a,b,i,v.left,prod,goal);
            visit(a,b,i,v.right,prod,goal);
        }
    }
    template<class Product,class Goal>
    void scan(const Groups &a,const Groups &b,Product prod,Goal goal) {
        for (int i:a.roots) for (int j:b.roots) visit(a,b,i,j,prod,goal);
    }
    template<class Product>
    void scan(const Groups &a,const Groups &b,Product prod) {
        scan(a,b,prod,[](const Profile &,const Profile &,const Profile &){return true;});
    }
    bool update(Family &target) const {
        assert(!fixed);
        for (const auto &z:more) add_ac(target,z);
        order(target);
        return !more.empty();
    }
};

Family fresh_rows(const Family &rows,const Family &old) {
    Family out;
    for (const auto &z:rows) if (!covers(old,z)) out.push_back(z);
    return out;
}
} // namespace
