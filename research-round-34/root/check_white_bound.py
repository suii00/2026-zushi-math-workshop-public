"""Verify the four closed families in White.md using the boundary rules of General.md."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parents[2] / "research-round-32/matching/check_general.cpp"
BODY = r"""
enum {A, B};
enum {I, J};
array<Family<Table>,2> single;
array<Family<Choice>,2> paired;
long long roots=0, verified=0;

void credit(Table& z) {
    assert(z.bank<2*goal);
    if (z.bank<goal) return;
    z.bank-=goal;
    for (int k=0;k<N;k++) if (z[k]!=missing) z[k]+=k<W?2:4;
    clip(z);
}

bool step(int g) {
    const Table i=leaf(true,true), b=leaf(false,false), r=leaf(true,false);
    const auto prev=single;
    const auto part=paired;
    bool changed=false;
    auto put=[&](int c,Table z) {
        adjust(z,0);
        credit(z);
        assert(z[W]>=-4);
        if (g<0) { ++verified; ++roots; }
        changed|=single[c].store(z,g);
    };
    auto choose=[&](int c,Choice p) {
        assert(p.x.bank==p.y.bank);
        if (p.x.bank>=goal) {
            credit(p.x);
            credit(p.y);
            for (int &v:p.mix) if (v!=missing) v=min(2*cap,v+4);
        }
        adjust(p.x,1);
        adjust(p.y,1);
        for (int& v:p.mix) if (v!=missing) v+=(2-v)&3;
        if (g<0) ++verified;
        changed|=paired[c].store(p,g);
    };
    if (g<=0) { choose(I,Choice(i,b)); choose(J,Choice(r,b)); }
    for (auto& [p,h]:part[I].members) if (g<0||h==g-1) put(B,p.close(b,r,0,4));
    for (auto& [p,h]:part[J].members) if (g<0||h==g-1) put(A,p.close(b,i,4,0));
    for (int c:{A,B}) for (int d:{A,B}) if (c==B||d==B)
        for (auto& x:prev[c].members) for (auto& y:prev[d].members)
            if (g<0||max(x.generation,y.generation)==g-1) put(c,combine(x.t,y.t));
    for (int c:{I,J}) for (int d:{A,B}) if (c==J||d==B)
        for (auto& x:part[c].members) for (auto& y:prev[d].members)
            if (g<0||max(x.generation,y.generation)==g-1) choose(c,x.t.append(y.t));
    return changed;
}
}
"""

END = r"""
    assert(goal==11 && words[1]=="D" && words[2]=="U" && slots[0]==make_pair(1,2));
    int g=0;
    while (step(g)) ++g;
    assert(!step(-1));
    cout<<"generation "<<g<<" | A B I J";
    for (const auto& family:single) cout<<" "<<family.members.size();
    for (const auto& family:paired) cout<<" "<<family.members.size();
    cout<<"\nproductions "<<verified<<", completed "<<roots<<endl;
}
"""


def main():
    src = SOURCE.read_text(encoding="utf-8")
    prefix = src[:src.index("Table square()")] + src[src.index("Table combine("):src.index("enum {A,B,Z,")]
    prefix = prefix.replace("goal=6;", "goal=11;")
    adjust = src[src.index("void adjust("):src.index("bool step(")]
    setup = src[src.index("int main() {"):src.index("    int g=0;")]
    with TemporaryDirectory() as tmp:
        cpp = Path(tmp) / "bound.cpp"
        exe = Path(tmp) / "bound"
        cpp.write_text(prefix + adjust + BODY + setup + END, encoding="utf-8")
        run(["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-pedantic",
             str(cpp), "-o", str(exe)], check=True)
        run([str(exe)], check=True)


if __name__ == "__main__":
    main()
