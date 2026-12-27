// CliqueProducts.md. Inputs come from ThetaProducts.md and Ptolemaic.md.
#include "clique_products.hpp"

namespace {
Profile both(const Profile &x,const Profile &y) {
    static const JointBoundary boundary;
    return boundary.join(x,y,5);
}

Family close_all(Family rows) {
    order(rows);
    Family old;
    for (int i=0;;++i) {
        Groups all(rows),fresh(fresh_rows(rows,old));
        Test add(rows,false);
        add.scan(fresh,all,both);
        add.scan(fresh,all,merge_at_root);
        if (i) add.scan(all,fresh,merge_at_root);
        old=rows;
        if (!add.update(rows)) return rows;
    }
}

Family close_multiple(const Family &rows) {
    Groups all(rows);
    Family out,old;
    Test base(out,false);
    base.scan(all,all,both);
    base.update(out);
    for (;;) {
        Groups fresh(fresh_rows(out,old));
        Test add(out,false);
        add.scan(fresh,all,merge_at_root);
        old=out;
        if (!add.update(out)) return out;
    }
}

int two(const Profile &z) {
    return max(z.v[S+1],z.v[index_of("UCD")]+z.v[index_of("DUC")]);
}
int eight(const Profile &z) {
    auto f=[&](const string &w) {return z.v[index_of(w)];};
    auto d=f("D"),u=f("U"),c=f("UC"),a=f("UCUC");
    int du=max(d+u,z.v[S]);
    int dc=max(d+c,z.v[S+1]);
    int ul=max(u+f("DL"),z.v[S+4]);
    return max({two(z),f("DL")+f("UCU"),f("DD")+a,
                ul+c,u+f("DC")+f("UCD"),2*d+a,
                f("DLC")+u+max(du+c,dc+u)});
}

void verify(const Family &rows,const Family &multi,const Family &base,const Family &extra) {
    Groups all(rows),many(multi);
    Test a(rows,true),k(multi,true);
    for (const auto &u:base) a.accept(u);
    for (const auto &u:extra) a.accept(u);
    int zeros=0,weak=0,weak_multi=0;
    for (const auto &u:rows) {
        assert(good(u));
        if (!u.good1()) {
            assert(u.t);
            ++weak;
        }
        if (nontrivial(u)) {
            assert(eight(u)>=0);
            zeros+=eight(u)==0;
        }
    }
    for (const auto &u:multi) {
        assert(nontrivial(u) && u.good1() && two(u)>=0);
        assert(merge_at_root(leaf(),u).good1());
        weak_multi+=two(u)==0;
        a.accept(u);
    }
    a.scan(all,all,merge_at_root,[](const Profile &x,const Profile &,const Profile &z) {
        return (!nontrivial(x) && z.t) || z.good1();
    });
    assert(a.pairs==rows.size()*rows.size());
    k.scan(all,all,both);
    k.scan(many,all,merge_at_root);
    assert(k.pairs==(rows.size()+multi.size())*rows.size());
    cout<<"all "<<rows.size()<<" multiple "<<multi.size()<<" weak "<<weak
        <<" eight zeros "<<zeros<<" two zeros "<<weak_multi<<endl;
    cout<<"products "<<a.pairs<<" + "<<k.pairs<<" = "<<a.pairs+k.pairs<<endl;
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==4);
    build_rules();
    positive_limit=12;
    ifstream in1(argv[1]),in2(argv[2]);
    Family base,extra;
    rank_three::read(in1,base,4168);
    rank_three::read(in2,extra,399);
    in1>>ws;in2>>ws;
    assert(in1.eof() && in2.eof());
    auto rows=close_all(base);
    auto multi=close_multiple(rows);
    verify(rows,multi,base,extra);
    ofstream out(argv[3]);
    assert(out);
    rank_three::write(out,rows);
    rank_three::write(out,multi);
    out.close();
    assert(out);
}
