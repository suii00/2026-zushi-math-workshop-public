// A common family for all nontrivial connected rooted graphs of cycle rank
// at most three. Link with check_rank_three_contacts.cpp. See RankThreeTables.md.
#include "rank_three_rows.hpp"
namespace path_proof {
#include "check_loop_path.cpp"
}

namespace {
using namespace path_proof;
using namespace std;

void include_family(Family &f,const Family &add) {
    for (const auto &z:add) add_ac(f,z);
}

void check_cover(const Family &f,const Family &requirements) {
    for (const auto &p:requirements) assert(covers(f,p));
}

// Return the additional antichain; the base must be closed under tree stems.
Family close_stems(const Family &trees,const Family &base,const Family &seeds) {
    Family extra,previous;
    for (const auto &p:seeds) if (!covers(base,p)) add_ac(extra,p);
    for (;;) {
        auto now=extra;
        for (const auto &q:now) if (!covers(previous,q)) {
            // Artificial entries used by follow() are not whole graphs.
            if (!base.empty()) assert(good(q));
            for (const auto &p:trees) {
                auto z=merge_at_root(p,q);
                if (!covers(base,z)) add_ac(extra,z);
            }
        }
        if (all_of(extra.begin(),extra.end(),[&](const auto &z){return covers(now,z);})) break;
        previous=std::move(now);
    }
    return extra;
}

Profile reserve(const Profile &z) {
    return max_v(drop_full(z),shift_v(z,-2),z.t);
}

Family select_type(const Family &trees,int kind) {
    Family out;
    for (const auto &p:trees) if ((nonsingleton(p)?p.t:2)==kind) out.push_back(p);
    return out;
}

// Follow the path within a tree from an arbitrary old contact to v.
// The extra point q is forbidden in computing the independence number.
Family follow(const Family &trees,const Family &qs) {
    Family seeds;
    for (const auto &q:qs) for (const auto &a:trees)
        add_ac(seeds,merge_at_root(a,lift_B(q,q.t)));
    Family reached=close_stems(trees,{},seeds);
    check_cover(reached,seeds);
    for (const auto &a:trees) for (const auto &z:reached)
        assert(covers(reached,merge_at_root(a,z)));
    return reached;
}

// In the optional case first take the cut at q. On a weak row use a cut at p
// and one along the tree. A row already covered by "known" needs no refinement.
Family optional_four(const Family &trees,const Family &known) {
    Family endpoints[3];
    Family lower;
    for (int kind:{2,1,0}) {
        auto ps=select_type(trees,kind);
        Family rs;
        for (const auto &p:ps) for (const auto &s:trees) if (nonsingleton(s))
            add_ac(rs,merge_at_root(p,s));
        for (int type:{2,1,0}) {
            auto qs=select_type(trees,type);
            Family bounds,inner,via,steps,mix;
            for (const auto &r:rs) for (const auto &q:qs) {
                auto z=shift_v(merge_at_root(r,reserve(q)),q.t*(1-r.t));
                z.t=r.t;
                if (!covers(known,z)) add_ac(bounds,z);
            }
            if (bounds.empty()) continue;
            for (const auto &q:qs) for (const auto &s:trees) if (nonsingleton(s)) {
                auto h=merge_at_root(q,s);
                add_ac(inner,lift_B(h,h.t));
            }
            for (const auto &p:ps) for (const auto &h:inner)
                add_ac(via,lift_B(merge_at_root(p,h),p.t));
            assert(!via.empty());
            for (const auto &a:bounds) {
                if (a.t) add_ac(mix,a);
                else for (const auto &v:via) {
                    assert(!v.t);
                    add_ac(mix,max_v(a,v,0));
                }
            }
            if (endpoints[type].empty()) endpoints[type]=follow(trees,qs);
            for (const auto &p:ps) for (const auto &x:endpoints[type])
                add_ac(steps,merge_at_root(p,x));
            for (const auto &a:mix) if (!covers(known,a)) {
                bool matched=false;
                for (const auto &v:steps) if (a.t==v.t) {
                    matched=true;
                    auto z=max_v(a,v,a.t);
                    if (!covers(known,z)) add_ac(lower,z);
                }
                assert(matched);
            }
            cout << "optional types " << kind << ' ' << type << " reach "
                 << endpoints[type].size() << " bounds " << bounds.size() << " via "
                 << via.size() << " extra " << lower.size() << endl;
        }
    }
    return lower;
}
} // namespace

int main(int argc,char **argv) {
    using namespace path_proof;
    using namespace std;
    assert(argc==2);
    Family f;
    assert(check_cactus_all(f)==0);
    sort(f.begin(),f.end(),[](const auto &a,const auto &b) {
        return tie(a.t,a.v)<tie(b.t,b.v);
    });
    auto trees=find_tree_family();
    auto rows=rank_three::contacts();
    assert(rank_three::pack(f)==rows.cactus && rank_three::pack(trees)==rows.trees);
    assert(f.size()==487 && trees.size()==222);
    check_cover(f,trees);

    Certificate cert(f);
    assert(cert.start() && cert.close() && cert.verify());
    Family core;
    for (const auto &p:f) if (nonsingleton(p)) add_ac(core,p);
    include_family(core,cert.extra);
    assert(core.size()==8969);
    LoopProof path(f,cert.extra);
    assert(path.start() && path.loop());
    auto adjacent=rank_three::unpack<Family>(rows.three);
    auto four=rank_three::unpack<Family>(rows.four);
    auto loops=close_stems(trees,core,path.candidates);
    auto neighbour=close_stems(trees,core,adjacent);
    Family all=core;
    include_family(all,loops);
    include_family(all,neighbour);
    cout << "loops " << loops.size() << " adjacent " << neighbour.size()
         << " combined " << all.size() << endl;
    auto optional=optional_four(trees,all);
    Family seeds=optional;
    include_family(seeds,four);
    auto extra=close_stems(trees,all,seeds);
    include_family(all,extra);

    // Final verification uses the finished family only, no generation heuristic.
    check_cover(all,core);
    check_cover(all,path.candidates);
    check_cover(all,adjacent);
    check_cover(all,four);
    check_cover(all,optional);
    check_cover(all,loops);
    check_cover(all,neighbour);
    for (const auto &z:all) {
        assert(nonsingleton(z) && good(z));
        for (const auto &p:trees) assert(covers(all,merge_at_root(p,z)));
    }
    cout << "more " << extra.size() << " certified " << all.size()
         << " tree stems " << all.size()*trees.size() << endl;
    assert(all.size()==11657);
    ofstream out(argv[1]);
    assert(out);
    out << "3 " << W << ' ' << N << ' ' << missing << '\n';
    rank_three::write(out,f);
    rank_three::write(out,trees);
    rank_three::write(out,core);
    rank_three::write(out,all);
    out.close();
    assert(out);
}
