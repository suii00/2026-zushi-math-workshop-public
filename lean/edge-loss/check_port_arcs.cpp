// PortArcs.md. First add the connecting pairs, then recompute
// components with a perfect matching using the new entry classes.
#define CHECK_OWNER_ARCS
#include "check_owner_arcs.cpp"

namespace port_arcs {
using namespace owner_arcs;
struct PortArcs:Arcs{
    void run(){
        saturate();
        branches();
        augment();
        auto old=pool[entry];

        // X temporarily represents a swappable mate. The Y tables
        // already contain the cases coming from pairs.
        pool[X].clear();
        seen[X].clear();
        attach();
        prepare();
        components();
        close_paths();
        endpoints();
        interior();
        compress();

        // Return X to its role as a child of a connecting pair.
        pool[X].clear();
        seen[X].clear();
        augment();
        check(pool[entry]==old);
        openings();
        auto w=reduce(both()),c=reduce(others());
        cycles(w,c);
    }
};
}

#ifndef CHECK_PORT_ARCS
int main(){
    port_arcs::PortArcs solver;
    solver.run();
}
#endif
