"""Four.md. Recheck all component rules after adding paths and stars of order four."""
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MATCH = ROOT / "research-round-32/matching"
sys.path.insert(0, str(MATCH))
from check_three import adjacent, component, instrument, three


RULES = r"""
    const auto partial=paths;
    auto four=[&](Four a) {
        for(auto& t:a.t)adjust(t,0);
        for(auto& row:a.mix)for(int& z:row)if(z!=missing)z=min(2*cap,z+((-z)&3));
        if(g<0)++verified;
        changed|=paths.store(a,g);
    };
    for(const auto& [p,h]:part[I].members)if(p.x[0]==missing && (g<0||h==g-1)){
        for(int low:{-1,0,1,2,4,8,9})for(bool star:{false,true}){
            if(star && low==9)continue;
            four(start_four(p,star,low));
        }
    }
    for(const auto& [p,h]:partial.members){
        if(!p.star && (g<0||h==g-1))choose(STEP,wrap_path(p));
        if(p.star) {
            for(const auto& [q,j]:part[I].members)
                if(q.x[0]==missing && (g<0||max(h,j)==g-1))choose(STEP,wrap_star(p,q));
        } else for(const auto& [q,j]:prev[E].members)
            if(g<0||max(h,j)==g-1)four(append_four(p,q));
    }
"""


def source():
    base = (MATCH / "check_general.cpp").read_text(encoding="utf-8")
    prev = (ROOT / "research-round-31/matching/check_quarter.cpp").read_text(encoding="utf-8")
    text = three(adjacent(component(instrument(base, prev))))
    header = (HERE / "four.hpp").read_text(encoding="utf-8")

    def edit(anchor, replacement):
        nonlocal text
        if text.count(anchor) != 1:
            raise ValueError("Unexpected source near " + anchor)
        text = text.replace(anchor, replacement)

    start = "bool step(int g) {"
    edit(start, header + "\n" + start)
    build = "put(G,p.close(b,r,0,4));"
    edit(build, build + RULES)
    stop = "    assert(!step(-1));\n    const auto first"
    edit(stop, r"""
    assert(!paths.members.empty());
    size_t stars = 0;
    for (auto& entry : paths.members) stars += entry.t.star;
    assert(stars && stars<paths.members.size());
    cout<<"tables for path and star "<<paths.members.size()-stars<<" "<<stars<<"\n";
    assert(!step(-1));
    const auto first""")
    return text


if __name__ == "__main__":
    with TemporaryDirectory() as name:
        driver = Path(name) / "four.cpp"
        driver.write_text(source(), encoding="utf-8")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        program = driver.with_suffix("")
        run(["c++", *flags, driver, "-o", program], check=True)
        run([program], check=True)
