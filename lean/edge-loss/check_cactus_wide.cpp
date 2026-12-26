// Seven inner vertices on an arc. See CactusWideMarks.md.
#define CHECK_CACTUS_WIDE
#include "check_cactus_interval_six.cpp"

namespace {
struct Seven : Intervals {
    using Intervals::Intervals;

    // Charge u[i-1] and read back across the prefix to the extra
    // vertex p. Neither p nor the extra vertex at the other end is
    // charged. Keep a universal right input, as at a cycle projection.
    Row blocked(const Row &u) {
        Row bad;
        for (int j=0;j<static_cast<int>(f.size());++j) {
            bool ok=false;
            for (int i=1;i<=5&&!ok;++i) {
                int hi=(u[i-1]&1)?0:at(u[i-1]).t;
                for (int d=hi;d>=0;--d) {
                    if (universal(route.arm(u,i,f[j],d))) {
                        ok=true;
                        break;
                    }
                }
            }
            if (!ok) bad.push_back(j);
        }
        return bad;
    }

    bool verify_seven() {
        if (f.size()!=487||!bare(f[0])||bare(f[10])||bare(f[24])) return false;
        Rows rows=pairs();
        for (int k=2;k<=5;++k) {
            erase_if(rows,[&](const Row &u) {
                return usable(u)||usable(Row(u.rbegin(),u.rend()));
            });
            cout<<"middle "<<k<<" pending "<<rows.size()<<endl;
            if (k==5) break;
            // Join two surviving words overlapping in k-1 vertices.
            Rows next;
            for (const Row &u:rows) for (const Row &v:rows) {
                if (!equal(u.begin()+1,u.end(),v.begin())) continue;
                Row w=u;
                w.push_back(v.back());
                next.insert(w);
            }
            rows=std::move(next);
        }
        Rows stalled;
        for (const Row &u:rows) {
            auto l=blocked(u),r=blocked(Row(u.rbegin(),u.rend()));
            if (l.empty()||r.empty()) continue;
            if (l!=Row{0}||r!=Row{0}) return false;
            stalled.insert(u);
            cout<<"both ends require table 0, middle";
            for (int i:u) cout<<" "<<i;
            cout<<endl;
        }
        for (const auto &p:f) if (!accepts(p)) return false;
        for (const auto &p:attachable) if (!accepts(p)) return false;
        return stalled==Rows{{0,1,48,1,0},{1,20,1,20,1}};
    }
};
}

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return Seven(f).verify_seven()?0:1;
}
