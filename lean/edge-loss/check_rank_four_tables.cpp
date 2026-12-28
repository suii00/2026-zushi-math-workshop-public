// Collect the certificates used in RankFourAll.md and verify compression.
// Each input is an output of the proof programs listed in RankFourTables.md.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"

namespace {
using Row = array<int,41>;
void collect(const string &name,initializer_list<size_t> sizes,set<Row> &rows) {
    ifstream input(name);
    assert(input);
    for (size_t count:sizes) {
        Family data;
        rank_three::read(input,data,count);
        for (const auto &v:rank_three::pack(data)) {
            // A nontrivial connected graph cannot finish on the empty word.
            if (v[1]==missing) rows.insert(v);
        }
    }
    input >> ws;
    assert(input.eof());
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==3);
    build_rules();
    const string base=string(argv[1])+"/";
    set<Row> all;
    collect(base+"chain.rows",{12172},all);
    collect(base+"products.rows",{4168},all);
    collect(base+"theta_contacts.rows",{14499},all);
    collect(base+"mandatory_entry.rows",{14036},all);
    collect(base+"optional_entry.rows",{17208},all);
    collect(base+"split_pair.rows",{11811},all);
    collect(base+"mixed_leaf.rows",{11599},all);
    collect(base+"cycle_pair.rows",{11649},all);
    collect(base+"leaf_parents.rows",{11770},all);
    collect(base+"leaf_twins.rows",{11687},all);
    collect(base+"paired_contacts.rows",{1679},all);
    collect(base+"contact_sets.rows",{487,4249},all);
    collect(base+"peel_contact.rows",{549,205},all);
    collect(base+"wide_contacts.rows",{549,1786},all);
    collect(base+"three_contacts.rows",{487,2417},all);
    collect(base+"tricyclic_contact.rows",{487,1258},all);
    auto data=rank_three::unpack<Family>({all.begin(),all.end()});
    Family kept;
    for (const auto &z:data) add_ac(kept,z);
    int mandatory=0;
    for (const auto &z:kept) {
        mandatory+=z.t;
        assert(good(z));
    }
    for (const auto &z:data) assert(covers(kept,z));
    cout << "distinct " << data.size() << " retained " << kept.size()
         << " optional " << kept.size()-mandatory << " mandatory " << mandatory << endl;
    ofstream output(argv[2]);
    assert(output);
    rank_three::write(output,kept);
    output.close();
    assert(output);
}
