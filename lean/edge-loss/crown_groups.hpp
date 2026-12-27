#pragma once
// First allow any number of tree children at the same root, then a
// tree-decorated stem to the designated root. See LeafParents.md.
namespace {
struct CrownGroups : EntryGroups {
    using EntryGroups::EntryGroups;
    Family roots,failed;

    bool at_root(const Profile &z) {
        if (covers(roots,z)) return true;
        if (frozen) return false;
        // Failed attempts only trigger a different cut. They do not
        // participate in the final verification with insertion disabled.
        for (const auto &w:failed) if (weaker(z,w)) return false;
        Family seen;
        deque<Profile> pending{z};
        while (!pending.empty()) {
            auto u=pending.front();
            pending.pop_front();
            if (covers(roots,u) || covers(seen,u)) continue;
            if (!accept(u)) {
                erase_if(failed,[&](const auto &w){return weaker(w,z);});
                failed.push_back(z);
                return false;
            }
            add_ac(seen,u);
            for (const auto &v:trees) {
                auto w=merge_at_root(u,v);
                if (!covers(roots,w) && !covers(seen,w)) pending.push_back(w);
            }
        }
        for (const auto &u:seen) add_ac(roots,u);
        return true;
    }
    void freeze_roots() {
        freeze();
        failed.clear();
        for (const auto &u:roots) {
            assert(covered(u));
            for (const auto &v:trees) assert(at_root(merge_at_root(u,v)));
        }
        cout<<"fixed root "<<roots.size()<<" products "<<roots.size()*trees.size()<<endl;
    }
    void require_roots(const Family &rows,const string &label) {
        assert(!rows.empty());
        for (const auto &u:rows) assert(at_root(u));
        cout<<label<<" rows "<<rows.size()<<endl;
    }
};
} // namespace
