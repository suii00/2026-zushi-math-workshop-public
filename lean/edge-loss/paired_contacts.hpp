#pragma once
// Two simultaneous bounds, according to the parity of the number of
// unconstrained contacts. See PairedContacts.md. Include after entry_groups.hpp.
namespace {
struct PairedContacts : EntryGroups {
    using EntryGroups::EntryGroups;

    // A formal bit, reset at each attachment, keeps the reference equal to
    // one plus the independence number after deleting all contacts.
    static Profile attach(const Profile &x,const Profile &y) {
        assert(x.t==1);
        auto z=merge_at_root(x,y);
        z.t=1;
        return z;
    }
    using Duo=pair<Profile,Profile>;
    using Duos=vector<Duo>;

    static bool below(const Duo &u,const Duo &v) {
        return weaker(u.first,v.first) && weaker(u.second,v.second);
    }
    static bool contains_weaker(const Duos &rows,const Duo &v) {
        return any_of(rows.begin(),rows.end(),[&](const auto &u){return below(u,v);});
    }
    static void insert(Duos &rows,const Duo &v) {
        if (contains_weaker(rows,v)) return;
        erase_if(rows,[&](const auto &u){return below(v,u);});
        rows.push_back(v);
    }
    static Duos initial(const Family &base) {
        Profile empty;
        empty.t=1;
        Duos out;
        for (const auto &x:base) insert(out,{x,empty});
        return out;
    }

    static Duo append(const Duo &u,const Profile &v) {
        auto vac=drop_full(v);
        return {max_v(attach(u.first,vac),shift_v(attach(u.second,v),-1),1),
                max_v(attach(u.second,vac),shift_v(attach(u.first,v),-1),1)};
    }
    static Duos advance(const Duos &rows,const Family &arms) {
        Duos out;
        for (const auto &u:rows) for (const auto &v:arms) insert(out,append(u,v));
        return out;
    }
    static Duos close(Duos rows,const Family &arms) {
        Duos old;
        while (true) {
            Duos more=rows;
            for (const auto &u:rows) if (!contains_weaker(old,u))
                for (const auto &v:arms) insert(more,append(u,v));
            if (all_of(more.begin(),more.end(),[&](const auto &z){
                    return contains_weaker(rows,z);
                })) break;
            old=std::move(rows);
            rows=std::move(more);
        }
        for (const auto &u:rows) for (const auto &v:arms)
            assert(contains_weaker(rows,append(u,v)));
        return rows;
    }
    static Family finish(const Duos &rows) {
        Family out;
        for (const auto &u:rows) add_ac(out,max_v(u.first,shift_v(u.second,-1),1));
        return out;
    }
};
} // namespace
