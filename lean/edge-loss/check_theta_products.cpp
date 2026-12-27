// ThetaProducts.md. The first pass generates a family. All cuts and all
// ordered pairs are tested again, with updates disabled, in the second.
#define CHECK_THETA_PRODUCTS
#include "check_theta_patterns.cpp"

namespace {
// Trial products suggested which bounds should be skipped in the first
// pass. Each line lists individual upper limits on fields of a weak row.
// These limits play no role in the verification pass.
Family filters() {
    Family rows;
    auto skip=[&](initializer_list<pair<int,int>> limits) {
        Profile z;
        for (int i=0;i<N;++i) z.v[i]=(i<S?12:24);
        for (auto [i,a]:limits) z.v.at(i)=a;
        rows.push_back(z);
    };
    skip({{2,2},{5,-3},{6,10},{12,-5}});
    skip({{2,2},{5,-2},{19,-3},{29,0}});
    skip({{3,0},{5,-4},{6,3},{10,3}});
    skip({{2,-1},{5,0},{13,-9},{29,5},{39,2}});
    skip({{10,0},{13,-9},{29,3},{34,-4}});
    skip({{2,-8},{5,3},{12,-9}});
    skip({{2,-11},{8,-15},{39,4}});
    skip({{2,-12},{3,-16},{13,-14},{39,4}});
    skip({{3,3},{28,-10},{39,2}});
    skip({{3,4},{28,3},{39,-11}});
    skip({{2,-13},{5,8},{10,-1},{12,-10}});
    skip({{2,-15},{8,-9},{34,-5},{39,5}});
    skip({{2,2},{8,-15},{34,-5},{39,5}});
    skip({{2,-15},{5,8},{34,-3}});
    skip({{2,-15},{34,-9}});
    skip({{35,-15}});
    skip({{3,-10},{12,-11},{39,-4}});
    skip({{2,-11},{5,4},{12,-10}});
    return rows;
}

Profile residue(Profile z,int r) {
    for (int i=0;i<N;++i) if (z.v[i]!=missing)
        z.v[i]+=((i<S?r:2*r)-z.v[i]+1000)%5;
    for (int i=0;i<S;i+=2) z.v[i]=max(z.v[i],z.v[i+1]);
    z.normalize();
    return z;
}

bool insert_all(Family &rows,const Profile &z) {
    if (covers(rows,z)) return false;
    bool change=false;
    for (int r=0;r<5;++r) {
        auto p=residue(z,r);
        if (covers(rows,p)) continue;
        add_ac(rows,p);
        change=true;
    }
    return change;
}

void check_all(const Family &rows,const Profile &z) {
    if (!covers(rows,z)) for (int r=0;r<5;++r) assert(covers(rows,residue(z,r)));
}

void order(Family &rows) {
    auto score=[](const Profile &z) {
        int h=0;
        for (int i=0;i<S;++i) h+=max(-10,z.v[i]);
        return h;
    };
    sort(rows.begin(),rows.end(),[&](const auto &x,const auto &y) {
        int a=score(x),b=score(y);
        if (a!=b) return a<b;
        return tie(x.t,x.v)<tie(y.t,y.v);
    });
}

Family products(const Family &cactus,const Family &theta) {
    Family rows,old;
    for (const auto &p:cactus) insert_all(rows,p);
    for (const auto &p:theta) insert_all(rows,p);
    for (int k=0;;++k) {
        order(rows);
        Family fresh,prior;
        for (const auto &z:rows) (covers(old,z)?prior:fresh).push_back(z);
        bool change=false;
        auto next=rows;
        auto scan=[&](const Family &left,const Family &right) {
            for (const auto &x:left) for (const auto &y:right)
                if (insert_all(next,merge_at_root(x,y))) change=true;
        };
        scan(fresh,rows);
        scan(prior,fresh);
        cout<<"step "<<k<<" fresh "<<fresh.size()<<" size "<<next.size()<<endl;
        if (!change) return rows;
        old=std::move(rows);
        rows=std::move(next);
    }
}

// The six sums and one five-word sum in the text. With at most five
// summands capped at 12 each (24 per pair), missing=-1000 cannot pass.
int balance(const Profile &z) {
    auto f=[&](const string &w) { return z.v[index_of(w)]; };
    auto d=f("D"),u=f("U"),c=f("UC"),a=f("UCUC");
    int pair_du=max(d+u,z.v[S]);
    int pair_dc=max(d+c,z.v[S+1]);
    int pair_ul=max(u+f("DL"),z.v[S+4]);
    return max({pair_dc,f("DL")+f("UCU"),f("DD")+a,
                pair_ul+c,u+f("DC")+f("UCD"),2*d+a,
                f("DLC")+u+max(pair_du+c,pair_dc+u)});
}

void verify(const Family &rows,const Family &cactus,PatternProof &proof) {
    proof.frozen=true;
    proof.excluded.clear();
    proof.mandatory_patterns();
    proof.optional_patterns();
    for (const auto &x:cactus) check_all(rows,x);
    for (const auto &x:proof.all) {
        assert(large(x) && x.good1());
        check_all(rows,x);
    }
    int zeros=0,eight=0,seven=0,bare=0;
    for (const auto &x:rows) {
        assert(good(x));
        if (!x.good1()) {
            ++zeros;
            assert(x.t);
        }
        if (large(x)) {
            assert(balance(x)>=0);
            seven+=balance(x)==0;
            eight+=best_8pattern(x)<0;
        } else ++bare;
        for (const auto &y:rows) {
            auto z=merge_at_root(x,y);
            assert((!large(x) && z.t) || z.good1());
            check_all(rows,z);
        }
    }
    cout<<"fixed "<<rows.size()<<" pairs "<<rows.size()*rows.size()
        <<" bare "<<bare<<" weak "<<zeros
        <<" seven tight "<<seven<<" old shortfalls "<<eight<<endl;
}
} // namespace

#ifndef CHECK_ROOT_BUNDLES
int main(int argc,char **argv) {
    assert(argc==2);
    Family cactus;
    assert(check_cactus_all(cactus)==0);
    sort(cactus.begin(),cactus.end(),[](const auto &a,const auto &b) {
        return tie(a.t,a.v)<tie(b.t,b.v);
    });
    auto trees=find_tree_family();
    assert(cactus.size()==487 && trees.size()==222 && positive_limit==8);
    for (const auto &p:trees) assert(covers(cactus,p));
    positive_limit=12;
    PatternProof proof(trees,cactus);
    proof.excluded=filters();
    proof.mandatory_patterns();
    proof.optional_patterns();
    auto rows=products(cactus,proof.all);
    verify(rows,cactus,proof);
    ofstream out(argv[1]);
    assert(out);
    rank_three::write(out,rows);
    out.close();
    assert(out);
}
#endif
