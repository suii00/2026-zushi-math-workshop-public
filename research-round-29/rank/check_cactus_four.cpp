// CactusFromFour.md. Check the final profiles in every case of
// RankFourTables.md except the five cases with new cuts.
#include "../../lean/edge-loss/rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "../../lean/edge-loss/check_cactus_ears.cpp"
#include "../../lean/edge-loss/Rank29Cactus.hpp"

namespace {
using Row=array<int,41>;

void collect(const string &path,initializer_list<size_t> sizes,set<Row> &rows) {
    ifstream in(path);
    assert(in);
    for (auto size:sizes) {
        Family f;
        rank_three::read(in,f,size);
        for (const auto &v:rank_three::pack(f)) if (v[1]==missing) rows.insert(v);
    }
    in>>ws;
    assert(in.eof());
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    string base=string(argv[1])+"/";
    build_rules();
    Family cactus,trees,small,three;
    ifstream input(base+"three.rows");
    int rank,w,n,m;
    assert(input>>rank>>w>>n>>m);
    assert(rank==3 && w==W && n==N && m==missing);
    rank_three::read(input,cactus,487);
    rank_three::read(input,trees,222);
    rank_three::read(input,small,8969);
    rank_three::read(input,three,11657);
    input>>ws;
    assert(input.eof());
    rank29::prepare(cactus,three);
    set<Row> rows;
    collect(base+"chain.rows",{12172},rows);
    collect(base+"products.rows",{4168},rows);
    collect(base+"cycle_pair.rows",{11649},rows);
    collect(base+"leaf_parents.rows",{11770},rows);
    collect(base+"leaf_twins.rows",{11687},rows);
    collect(base+"paired_contacts.rows",{1679},rows);
    collect(base+"contact_sets.rows",{487,4249},rows);
    collect(base+"peel_contact.rows",{549,205},rows);
    collect(base+"wide_contacts.rows",{549,1786},rows);
    collect(base+"three_contacts.rows",{487,2417},rows);
    collect(base+"tricyclic_contact.rows",{487,1258},rows);
    for (const auto &p:rank_three::unpack<Family>({rows.begin(),rows.end()})) {
        assert(rank29::allows(p));
        assert(rank29::outer->proof.accepts(p));
    }
    cout<<"remaining cases "<<rows.size()<<endl;
    ifstream in(base+"four.rows");
    Family old;
    rank_three::read(in,old,19916);
    in>>ws;
    assert(in.eof());
    int missed=0;
    for (const auto &p:old) {
        bool ok=rank29::outer->proof.accepts(p);
        assert(ok==rank29::allows(p));
        if (!ok) ++missed;
    }
    cout<<"old family insufficient "<<missed<<endl;
}
