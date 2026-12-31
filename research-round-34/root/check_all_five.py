"""Use all 232 labelled noncomplete five-point boards. See AllFive.md."""

from itertools import combinations_with_replacement, product
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "paired"))
from check_fan import GROUP, children, forward, groups
from check_two_contacts import boards

# Reuse the moves, state keys, and D/U/UC entry operations of check_six.cpp.
LOCAL = r"""
void goals(int h){
    goal=h;
    for(int k=0;k<=5;++k) for(int s=0;s<=31;++s){
        if(popcount(unsigned(s))!=k)continue;
        bool independent=true, ok=false;
        for(int z=s;z;z&=z-1){
           int a=low(z);
           for(int b=g[a]&s;b;b&=b-1){
               independent=false;
               for(int c=g[a]&~s;c;c&=c-1)
                  if(win[s^a^low(b)^low(c)])ok=true;
           }
        }
        win[s]=s!=31 && ((independent && k>=h)||ok);
    }
}
}  // namespace
int main(){
    n=5;full=31;p=1;
    for(int j=0;j<4;++j)v[j]=2<<j;
    for(int t=0;t<232;++t){
        for(int j=1;j<=16;j*=2){
            assert(std::cin>>g[j]);
            assert(g[j]>0 && g[j]<32 && !(g[j]&j));
        }
        for(int h:{1,2}){
            ++token;
            goals(h);
            for(int a=0;a<6561;++a){
                int w=0xbb0000, r=a;
                for(int j=3;j>=0;--j){
                    int d=r%9;
                    r/=9;
                    w|=(d==8?11:d)<<(4*j);
                }
                int mask=0;
                for(int k=0;k<3;++k)if(top(w,k))mask|=1<<k;
                std::cout<<mask;
            }
            std::cout<<'\n';
        }
    }
}
"""

def table(path):
    cpp = path / "all.cpp"
    exe = path / "local"
    src = (HERE / "check_six.cpp").read_text(encoding="utf-8")
    cpp.write_text(src[:src.index("void init(")] + LOCAL, encoding="utf-8")
    run(["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic",
         str(cpp), "-o", str(exe)], check=True)
    data = [" ".join(str(g[1 << j]) for j in range(5)) for g in boards()]
    assert len(data) == 232
    log = run([str(exe)], input="\n".join(data) + "\n", text=True,
              stdout=-1, check=True).stdout.splitlines()
    assert len(log) == 464 and all(len(a) == 6561 for a in log)
    return [[sum(int(x) << (3*i) for i, x in enumerate(col))
             for col in zip(*log[h::2], strict=True)] for h in range(2)]


def verify(rows, costs):
    one, two = costs
    assert len(rows) == 25
    assert GROUP == ("D", "U", "UC", "UD", "UL", "DC", "DD", "UCU")
    full = (1 << 696)-1
    for k in range(2, 5):
        done = maximum = 0
        for row in combinations_with_replacement(range(25), k):
            need = full
            options = [sorted(range(8), key=rows[i].__getitem__, reverse=True) for i in row]
            used = 0
            for w in product(*options):
                score = sum(rows[i][j] for i, j in zip(row, w, strict=True))
                if score < 0:
                    continue
                key = 0
                for x in w + (8,) * (4-k):
                    key = 9*key+x
                old = need
                need &= ~(one[key] if score >= 4 else two[key])
                used += (old != need)
                if not need:
                    break
            assert not need
            maximum = max(maximum, used)
            done += 1
        print(k, done, maximum, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    with TemporaryDirectory() as d:
        path = Path(d)
        profiles = groups(children(path, "forward", forward(), "E,D"))
        verify(profiles, table(path))


if __name__ == "__main__":
    main()
