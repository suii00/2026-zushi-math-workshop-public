// Six consecutive unmarked vertices allow one edge of a cycle to be
// removed before the two contact arms are assembled. See CactusMeeting.
#define CHECK_CACTUS_GRAFT
#include "check_cactus_graft.cpp"

namespace {
struct Intervals: Ordinary {
    Routing route;
    explicit Intervals(const Family &a):Ordinary(a),route(a) {}

    // Charge the last point. Its only possible one-move discount
    // uses two further vertices strictly inside the given interval.
    bool usable(const Row &u) {
        auto v=Row(u.begin()+1,u.end());
        int hi=(v.back()&1)?0:at(v.back()).t;
        for (int d=hi;d>=0;--d)
            if (universal(route.arm(v,static_cast<int>(v.size()),at(u[0]),d)))
                return true;
        return false;
    }
    bool verify_six() {
        auto rows=pairs();
        vector<Row> following(2*f.size());
        for (const auto &u:rows) following[u[0]].push_back(u[1]);
        for (int k=2;k<=6;++k) {
            erase_if(rows,[&](const Row &u){
                return usable(u)||usable(Row(u.rbegin(),u.rend()));
            });
            cout<<"interval "<<k<<" pending "<<rows.size()<<'\n';
            if (rows.empty()) {
                // Include the original ordinary family used for fast acceptance.
                for (const auto &p:f) if (!accepts(p)) return false;
                for (const auto &p:attachable) if (!accepts(p)) return false;
                return true;
            }
            Rows next;
            for (const auto &u:rows) for (int s:following[u.back()]) {
                Row v(u.begin()+1,u.end());
                v.push_back(s);
                if (!rows.contains(v)) continue;
                v.insert(v.begin(),u.front());
                next.insert(std::move(v));
            }
            rows=std::move(next);
        }
        return false;
    }
};
}

#ifndef CHECK_CACTUS_WIDE
int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    return Intervals(f).verify_six()?0:1;
}
#endif
