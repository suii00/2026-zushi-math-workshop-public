// Positive cutoffs for the bridge operation. See CactusBridgeChain.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"

namespace {
void read(istream &in,Family &f,Family &k,Family &l) {
    int rank,width,count,absent;
    assert(in >> rank >> width >> count >> absent);
    assert(rank==3 && width==W && count==N && absent==missing);
    Family trees;
    rank_three::read(in,f,487);
    rank_three::read(in,trees,222);
    rank_three::read(in,k,8969);
    rank_three::read(in,l,11657);
    in >> ws;
    assert(in.eof());
    assert(rank_three::pack(trees)==rank_three::pack(find_tree_family()));
    for (const auto &p:trees) assert(covers(f,p));
}

// Compare a fixed product with the original cutoff and the increased one.
// The indices identify rows in the output order of check_rank_three_tables.
pair<int,int> sample(const Family &f,const Family &l,int cutoff) {
    positive_limit=cutoff;
    auto e=leaf(), edge=merge_at_root(e,e);
    auto z=merge_at_root(f.at(0),l.at(11110));
    for (const auto &p:{e,edge,e}) z=merge_at_root(p,z);
    int single=missing, twice=missing;
    for (int i=0;i<W;++i) single=max(single,z.v[2*i]-fee[i]);
    for (int k=S;k<N;++k) {
        auto [i,j]=slots[k-S];
        twice=max(twice,z.v[k]-fee[i/2]-fee[j/2]);
    }
    cout << "cutoff " << cutoff << " margins " << single << ' ' << twice << endl;
    return {single,twice};
}

Family generate(const Family &f,const Family &k,const Family &l) {
    Family extra,last;
    for (const auto &z:l) if (!covers(k,z)) add_ac(extra,z);
    for (;;) {
        auto current=extra;
        for (const auto &z:current) if (!covers(last,z)) for (const auto &p:f) {
            auto next=merge_at_root(p,z);
            if (!covers(k,next)) add_ac(extra,next);
        }
        if (all_of(extra.begin(),extra.end(),[&](const auto &z){return covers(current,z);}))
            break;
        last=std::move(current);
    }
    auto all=k;
    for (const auto &z:extra) add_ac(all,z);
    cout << "extra " << extra.size() << " compressed " << all.size() << endl;
    return all;
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    Family f,k,l;
    read(cin,f,k,l);
    assert(sample(f,l,8)==make_pair(-1,-1));
    assert(sample(f,l,9)==make_pair(0,0));
    positive_limit=9;
    auto all=generate(f,k,l);
    // Recheck the final family without modifying it or using generation tests.
    for (const auto &z:k) assert(covers(all,z));
    for (const auto &z:l) assert(covers(all,z));
    for (const auto &z:all) {
        assert(good(z) && z.v[0]==missing);
        for (const auto &p:f) assert(covers(all,merge_at_root(p,z)));
    }
    cout << "verified " << all.size()*f.size() << endl;
    ofstream out(argv[1]);
    assert(out);
    rank_three::write(out,all);
    out.close();
    assert(out);
}
