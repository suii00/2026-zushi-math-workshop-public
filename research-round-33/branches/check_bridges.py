"""Bridges.md. Keep both the free and the empty endpoint at each bridge."""

from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
MATCHING = ROOT / "research-round-32/matching"
sys.path.insert(0, str(MATCHING))
from check_component import component
from check_general_products import instrument


FUSE = r"""
// For each run take either (free,empty) or (empty,free).
// x allows both, y requires the second.  The parent root stays on the left.
Choice fuse(const Choice& a,const Choice& d,int bonus) {
    Table x=add(a.x,d.y,bonus), y=add(a.y,d.x,bonus);
    for(int k=0;k<N;k++) x[k]=max(x[k],y[k]);
    clip(x);
    clip(y);
    Choice z(x,y);
    // For k < W, y[k] is a single score. The constructor already took x[k]+y[k].
    for(int k=W;k<R;k++) z.mix[k]=max(z.mix[k],y[unordered_slot(k)]);

    // First run free on the left, second run free on the right.
    auto offer=[&](int k,int i,int j,int m,int n){
        int left=ord[i][j]<0?both(a.x[i],a.y[j]):a.mix[ord[i][j]];
        int right=ord[n][m]<0?both(d.x[n],d.y[m]):d.mix[ord[n][m]];
        int prod=both(left,right);
        if(prod==missing) return;
        prod+=2*bonus;
        int t=unordered_slot(k);
        z.x[t]=max(z.x[t],k<W?ceil_half(prod):prod);
        z.mix[k]=max(z.mix[k],prod);
    };
    for(auto [k,i,m,j,n,r]:carry) offer(k,i,j,m,n);
    for(auto [k,i,j,m,n,r]:cross) if(m==n) offer(k,i,j,m,n);
    clip(z.x);
    for(int& v:z.mix) v=v< -4*cap?missing:min(v,2*cap);
    return z;
}

"""

ATOMS = r"""
        assert(words[0]=="" && words[1]=="D" && words[2]=="U" &&
               words[3]=="DC" && words[4]=="DD" && words[5]=="DL" &&
               words[7]=="UC" && words[9]=="UL" && slots[0]==make_pair(1,2));
        Table x,y;
        x.fill(missing);
        y.fill(missing);
        x[0]=x[3]=2;
        x[1]=y[1]=-2;
        choose(H1,Choice(x,y));
        changed|=single[P].store(x,g); // singleton cannot be the whole graph

        auto modes=[](int odd){
            if(odd) return vector<Triple>{{-2,2,2},{2,-2,2},{2,2,-2}};
            return vector<Triple>{{0,0,0}};
        };
        for(int e:{0,1}) for(int odd:{0,1}) for(auto [D,U,UC]:modes(odd)){
            auto atom=[&](){
                x.fill(missing);
                x[1]=D;
                x[2]=U;
                x[7]=UC;
                for(int k=0;k<W;k++) x[k]=max(x[k],y[k]);
                clip(x);
                clip(y);
                choose(e?H1:H0,Choice(x,y));
                put(P,x);
            };
            // One nontrivial component after root deletion.
            for(auto [a,b,c]:modes(odd^e)){
                y.fill(missing);
                y[2]=a-2*e;
                y[4]=b-2*e;
                y[5]=c-2*e;
                atom();
            }
            // Two or more. Stars use the singleton productions.
            y.fill(missing);
            y[1]=y[9]=2*(odd^e)-2*e;
            atom();
        }
"""

RULES = r"""
    for(int h:{H0,H1}) for(const auto& a:part[h].members){
        for(const auto& d:prev[E].members) if(g<0||max(a.generation,d.generation)==g-1){
            auto p=a.t.append(d.t);
            choose(h,p);
            put(P,p.x);
        }
        for(int l:{H0,H1}) for(const auto& d:part[l].members)
            if(g<0||max(a.generation,d.generation)==g-1){
                auto p=fuse(a.t,d.t,h==H1&&l==H1?2:0);
                choose(h==H1&&l==H0?H1:H0,p);
                put(P,p.x);
            }
    }
"""


def bridge_source():
    source = component(instrument(
        (MATCHING / "check_general.cpp").read_text(encoding="utf-8"),
        (ROOT / "research-round-31/matching/check_quarter.cpp").read_text(encoding="utf-8"),
    ))

    def edit(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("Unexpected verifier near " + old)
        source = source.replace(old, new)

    def replace(start, stop, block):
        i = source.index(start)
        edit(source[i:source.index(stop, i)], block)

    # Use the full scans throughout, in particular for mixed sums before clipping.
    edit("bool full_scan=false;", "const bool full_scan=true;")
    replace("    const auto first=verified", '    std::cout<<"generation ',
            "    assert(unpaired==0);\n")
    edit("II,NP", "II,H0,H1,NP")
    edit(' | II"', ' | II H0 H1"')
    edit("template<class T> struct Entry", FUSE + "template<class T> struct Entry")
    edit("adjust(p.x,1);", "int parity=c==II;\n        adjust(p.x,parity);")
    edit("adjust(p.y,1);", "adjust(p.y,parity);")
    edit("v+=(2-v)&3", "v+=(2*parity-v)&3")
    edit("z[W]>=(c==P?0:-4)", "z[W]>=-4")
    replace('        assert(words[7]=="UC" && slots[0]', "        if (g==0)", ATOMS)
    edit(",{P,E,P}", "")
    edit("    return changed;\n}", RULES + "    return changed;\n}")
    return source


def main():
    source = bridge_source()
    with TemporaryDirectory() as name:
        driver = Path(name) / "bridges.cpp"
        driver.write_text(source, encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    main()
