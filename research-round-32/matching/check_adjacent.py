"""Adjacent.md. Use up to two adjacent attachment points per component."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_component import component, instrument


START = r"""
        Table full,empty;
        full.fill(missing);
        empty.fill(missing);
        full[0]=full[3]=0;
        empty[1]=0;
        choose(I,Choice(full,empty));"""

END = r"""
    // The second attachment point has at least one E child.
    for (const auto& [p,h]:part[I].members)
        if (p.x[0]==missing && (g<0 || h==g-1)) {
            for (auto [a,d,c]:{Triple{-2,2,2},{0,0,0},{2,-2,2},
                                {2,2,-2},{4,4,missing}}) {
                Table l,m;
                l.fill(missing);
                m.fill(missing);
                l[1]=a;
                m[0]=m[3]=d;
                m[1]=c;
                clip(l);
                clip(m);
                put(A,p.close(l,m,0,0));
            }
        }"""

CHECK = r"""
    size_t other=0, multiple=0;
    for (int c:{A,P,E}) {
        assert(!single[c].members.empty());
        for (const auto& [t,h]:single[c].members) {
            assert(t.bank==0);
            assert(t[1]>=4 || t[2]>=-4 || t[W]>=0);
            if (c==E) assert(t[2]>=-4);
            ++other;
        }
    }
    for (const auto& [a,g]:single[T].members) if (a[0]==missing)
        for (const auto& [b,h]:single[G].members) {
            Table z=combine(a,b);
            assert(z.bank==0);
            adjust(z,0);
            assert(z[2]>=-4);
            ++multiple;
        }
    assert(other>0 && multiple>0);
    cout<<"outside T "<<other<<", at least two children "<<multiple<<"\n";"""


def adjacent(source):
    def edit(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("Unexpected verifier near " + old)
        source = source.replace(old, new)

    def after(anchor, new):
        edit(anchor, anchor+new)

    edit("P,T,E,G,NA", "P,T,E,G,A,NA")
    edit("II,NP", "II,I,NP")
    edit("P T E G\"", "P T E G A\"")
    edit(" | II\"", " | II I\"")
    edit("adjust(p.x,1);", "adjust(p.x,c==II);")
    edit("adjust(p.y,1);", "adjust(p.y,c==II);")
    edit("v+=(2-v)&3;", "v+=((c==II?2:0)-v)&3;")
    edit("c==P || c==T", "c==P || c==A || c==T")
    after("choose(II,Choice(i,b));", START)
    after("put(G,p.close(b,r,0,4));", END)
    after("{G,P,G},{P,E,P}", ",{G,A,G},{A,E,A}")
    after("choose(II,a.t.append(d.t));", r"""
    for (const auto& a:part[I].members) for (const auto& d:prev[E].members)
        if (g<0 || max(a.generation,d.generation)==g-1)
            choose(I,a.t.append(d.t));""")
    after("assert(verified==first && roots==checked && unpaired==0);", CHECK)
    return source


def main():
    folder = Path(__file__).resolve().parent
    previous = folder.parents[1] / "research-round-31/matching/check_quarter.cpp"
    source = adjacent(component(instrument(
        (folder / "check_general.cpp").read_text(encoding="utf-8"),
        previous.read_text(encoding="utf-8"),
    )))
    with TemporaryDirectory() as name:
        driver = Path(name) / "adjacent.cpp"
        driver.write_text(source, encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
