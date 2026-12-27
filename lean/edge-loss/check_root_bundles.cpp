// RootBundles.md. The first command repeats ThetaProducts and retains its
// initial rows. The second tests the six one-arm options for nonleaf inputs.
#define CHECK_ROOT_BUNDLES
#include "check_theta_products.cpp"

namespace {
void seeds(const char *base_path,const char *seeds_path) {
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
    ofstream base(base_path),out(seeds_path);
    rank_three::write(base,rows);
    rank_three::write(out,cactus);
    rank_three::write(out,proof.all);
    base.close();
    out.close();
    assert(base && out);
}

// Starting with a full parent and ending with it vacant, the six words
// D, U, DD, DL, DU and UC cost respectively 0, 1, 0, 1, 0 and 2 extra
// moves over the number of pegs removed from the arm.
int single_score(const Profile &p) {
    static const int d=index_of("D"),u=index_of("U"),dd=index_of("DD"),
        dl=index_of("DL"),du=index_of("DU"),uc=index_of("UC");
    return max({p.v[d],p.v[u]-5,p.v[dd],p.v[dl]-5,p.v[du],p.v[uc]-10});
}

void extend(const char *seeds_path,const char *ptol_path,
            const char *products_path,const char *out_path) {
    build_rules();
    positive_limit=12;
    ifstream seeds_in(seeds_path),ptol_in(ptol_path),all_in(products_path);
    Family cactus,theta,ptol,all,multi;
    rank_three::read(seeds_in,cactus,487);
    rank_three::read(seeds_in,theta,2649);
    rank_three::read(ptol_in,ptol,399);
    rank_three::read(all_in,all,4412);
    rank_three::read(all_in,multi,1230);
    seeds_in>>ws;
    ptol_in>>ws;
    all_in>>ws;
    assert(seeds_in.eof() && ptol_in.eof() && all_in.eof());

    // Bit zero is already covered by the unrestricted family.
    Family keep;
    int tested=0,negative=0;
    auto test=[&](const Profile &z) {
        if (!z.t || !large(z)) return;
        ++tested;
        int s=single_score(z);
        assert(s>=-4);
        if (s<0) {
            ++negative;
            add_ac(keep,z);
        }
    };
    for (auto rows:{&cactus,&theta,&ptol,&multi})
        for (const auto &z:*rows) test(z);
    for (const auto &y:multi) test(merge_at_root(leaf(),y));
    int pairs=0;
    for (const auto &x:all) if (large(x) && x.t)
        for (const auto &y:all) if (!y.t) {
            test(merge_at_root(x,y));
            ++pairs;
        }
    cout<<"nonleaf bit one "<<tested<<" left nontrivial products "<<pairs
        <<" negative "<<negative<<" retained "<<keep.size()<<endl;
    ofstream out(out_path);
    rank_three::write(out,keep);
    out.close();
    assert(out);
}
} // namespace

int main(int argc,char **argv) {
    if (argc==4 && string(argv[1])=="seeds") seeds(argv[2],argv[3]);
    else {
        assert(argc==6 && string(argv[1])=="extend");
        extend(argv[2],argv[3],argv[4],argv[5]);
    }
}
