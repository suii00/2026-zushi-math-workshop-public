"""Three.md. Use up to three connected attachment points per component."""

from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_adjacent import adjacent, component, instrument


def scores():
    rows = []
    for values in ((0, 4), (-2, 2)):
        for a, b, c in product(values, repeat=3):
            if (a, b, c).count(-2) > 1:
                continue
            # Bit masks of final holes along the path A, B, C.
            row = ("missing", a, b, max(-a, -b), c,
                   max(-a, -c), max(-b, -c), "missing")
            rows.append("{" + ",".join(map(str, row)) + "}")
    if len(rows) != 12:
        raise ValueError("Expected twelve score patterns")
    return ",\n            ".join(rows)


PATH = r"""
    // Start from C, with a nonempty collection of E children.
    for (const auto& [p,h]:part[I].members)
        if (p.x[0]==missing && (g<0 || h==g-1)) {
            for (const auto& f:array<array<int,8>,12>{{
            SCORE_ROWS
            }}) {
                // Assume A ends occupied (0) or empty (1). Attach C at B.
                auto middle=[&](int a) {
                    Table x,y;
                    x.fill(missing);
                    y.fill(missing);
                    x[0]=x[3]=f[a];
                    x[1]=f[a+2];
                    y[0]=y[3]=f[a+4];
                    y[1]=f[a+6];
                    clip(x);
                    clip(y);
                    return p.close(x,y,0,0);
                };
                Choice q(middle(0),middle(1));
                // Preserve sums when the two procedures end differently at A.
                static const vector<Triple> use=[]() {
                    vector<Triple> v;
                    for (auto t:single_rules)
                        if (t[1]==0 || t[1]==1 || t[1]==3) v.push_back(t);
                    return v;
                }();
                for (auto [o,b,c]:use) for (auto [u,d,e]:use) {
                    int at=ord[o][u], below=ord[c][e];
                    if (at<0 || below<0) continue;
                    for (int j:{0,1}) for (int k:{0,1}) {
                        int gain=both(f[(b==1?2:0)+4*j],f[1+(d==1?2:0)+4*k]);
                        int extra=missing;
                        if (j!=k) extra=p.mix[j?ord[e][c]:below];
                        else if (below>=W) extra=(j?p.y:p.x)[unordered_slot(below)];
                        q.mix[at]=max(q.mix[at],both(gain,extra));
                    }
                }
                choose(STEP,q);
            }
        }

    for (const auto& [p,h]:part[STEP].members) {
        if (g<0 || h==g-1) {
            // At A, attach B as a child. Extra E children at A come later.
            Table x,y;
            x.fill(missing);
            y.fill(missing);
            x[0]=x[3]=0;
            y[1]=0;
            put(PATH,p.close(x,y,0,0));
        }
        for (const auto& [q,j]:part[I].members)
            if (q.x[0]==missing && (g<0 || max(h,j)==g-1)) {
                // Alternatively, at B attach A as a child.
                auto z=q.close(p.x,p.y,0,0);
                for (auto [k,a,c,b,d,o]:cross) {
                    int s=ord[a][c];
                    if (s<0) continue;
                    assert(ord[b][d]==o);
                    int v=both(p.mix[s],q.mix[o]);
                    if (v==missing) continue;
                    int t=unordered_slot(k);
                    z[t]=max(z[t],k<W?ceil_half(v):v);
                }
                clip(z);
                put(PATH,z);
            }
    }"""


def three(source):
    def edit(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("Unexpected verifier near " + old)
        source = source.replace(old, new)

    def after(anchor, new):
        edit(anchor, anchor+new)

    edit("P,T,E,G,A,NA", "P,T,E,G,A,PATH,NA")
    edit("II,I,NP", "II,I,STEP,NP")
    edit('P T E G A"', 'P T E G A PATH"')
    edit(' | II I"', ' | II I STEP"')
    edit("c==P || c==A", "c==PATH || c==P || c==A")
    after("put(G,p.close(b,r,0,4));", PATH.replace("SCORE_ROWS", scores()))
    after("{G,A,G},{A,E,A}", ",{G,PATH,G},{PATH,E,PATH}")
    after("choose(I,a.t.append(d.t));", r"""
    for (const auto& a:part[STEP].members) for (const auto& d:prev[E].members)
        if (g<0 || max(a.generation,d.generation)==g-1)
            choose(STEP,a.t.append(d.t));""")
    edit("outside T ", "outside T and PATH ")
    return source


def main():
    folder = Path(__file__).resolve().parent
    previous = folder.parents[1] / "research-round-31/matching/check_quarter.cpp"
    source = three(adjacent(component(instrument(
        (folder / "check_general.cpp").read_text(encoding="utf-8"),
        previous.read_text(encoding="utf-8"),
    ))))
    with TemporaryDirectory() as name:
        driver = Path(name) / "three.cpp"
        driver.write_text(source, encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
