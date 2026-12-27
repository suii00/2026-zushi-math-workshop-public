// A tree cannot realize the weakest optional-root score in PrivateCut.md.
#define CHECK_CACTUS_EARS
#include "check_unicyclic_sharp.cpp"

#ifdef NDEBUG
#error "Assertions required"
#endif

int main() {
    build_rules();
    auto trees=find_tree_family();
    assert(trees.size()==222 && covers(trees,leaf()));
    int optional=0,weak=0;
    for (const auto &v:trees) {
        for (const auto &z:trees) assert(covers(trees,merge_at_root(v,z)));
        if (v.t) continue;
        ++optional;
        auto f=[&](const string &w) { return v.v[index_of(w+"_")]; };
        auto b=max({f("D"),f("U"),f("DD"),f("DL")-5,f("DU")+5,
                    f("UC")-5,f("UL")});
        assert(b>=-1);
        weak+=b==-1;
    }
    cout<<"trees "<<trees.size()<<" products "<<trees.size()*trees.size()
        <<" optional "<<optional<<" base -1 "<<weak<<endl;
}
