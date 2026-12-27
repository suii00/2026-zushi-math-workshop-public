// Print the lower-bound tables used by the path calculation in BranchRelay.md.
#define TREE_COST_LIBRARY
#include "check_tree_cost.cpp"

int main(){
    build_rules();
    const auto e=leaf();
#ifdef CHECK_TREE_OPTIMAL
    vector<Profile> stars;
    for(auto p=e;!covers(stars,p);p=merge_at_root(p,e))stars.push_back(p);
    assert(stars.size()==4&&covers(stars,e));
    const auto trees=find_family(stars,false);
    assert(trees.size()==1048);
    for(const auto &p:stars){
        assert(covers(stars,merge_at_root(p,e)));
        assert(covers(trees,p));
    }
#else
    const auto trees=find_family({e},true);
    assert(trees.size()==270&&covers(trees,e));
#endif
    for(const auto &p:trees){
        assert(p.good());
        for(const auto &q:trees){
#ifdef CHECK_TREE_OPTIMAL
            if(q.singleton)continue;
#endif
            assert(covers(trees,merge_at_root(p,q)));
        }
    }
    cout<<size_weight<<" "<<peg_weight<<" "<<missing<<" "<<W<<" "<<trees.size()<<"\n";
    for(const auto &w:words)cout<<(w.empty()?"-":w)<<" ";
    cout<<"\n";
    for(auto [i,j]:slots)cout<<i<<" "<<j<<" ";
    cout<<"\n";
    for(const auto &p:trees){
        cout<<p.t;
        for(int a:p.v)cout<<" "<<a;
        cout<<"\n";
    }
}
