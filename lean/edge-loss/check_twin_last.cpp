// TwinLast.md. Only the rank-three component at the second entrance
// remains. Paths of length zero or three hang from the first entrance.
#include "twin_entrance.hpp"

namespace {
constexpr Credits short_arm={
    0,0,5,5,0,0,-15,-15,-5,-5,-10,-10,0,0,0,0,5,5,
    0,0,-40,-40,-35,-35,-15,-15,-20,-20,-5,-5,-10,-10,0,0};
constexpr Credits long_arm={
    3,3,3,3,3,3,-2,-2,8,8,3,3,3,3,-2,-2,3,3,
    3,3,-17,-17,-12,-12,3,3,-2,-2,-2,-2,-2,-2,3,3};
constexpr Credits moved={
    1,1,1,1,-4,-4,1,1,6,6,6,6,1,1,-9,-4,1,1,
    1,1,-14,-14,-49,-39,-4,-4,1,1,-19,-9,-24,-14,1,1};
constexpr Credits common={
    -13,2,-3,2,-23,7,-8,-8,-3,2,-3,-3,-3,7,-28,-13,-3,2,
    -13,2,-28,-28,-33,-33,-18,-13,-18,-18,-38,-8,-43,-28,-3,-3};
constexpr Credits two_moves={
    0,5,0,10,-5,5,-45,-45,0,0,5,5,5,5,-10,-10,0,5,
    0,0,-215,-215,-210,-210,-110,-110,-105,-105,-105,-5,-110,-110,0,0};

struct Finish {
    const TwinInput &g;
    P e=leaf(),path;
    explicit Finish(const TwinInput &data) : g(data),path(g.zero[4]) {
        assert(weaker(path,M(e,M(e,M(e,e)))));
    }

    // Keep one contact and pay for the other one only if needed.
    bool works(const P &s,bool tail) const {
        int r=tail?1:4;
        auto v=arm_round(s,r);
        if (bound(v,tail?long_arm:short_arm,r)>=0) return true;
        return square(one_step(M(tail?path:e,v)),true)>=0;
    }

    // The compulsory leaf at the entrance is followed by a vertex
    // of degree two. The next vertex is compulsory on the remaining board.
    bool further(const P &x) const {
        assert(x.t);
        return works(M(e,M(e,arm_round(x,2))),false);
    }

    void bridges() const {
        long first=0,next=0;
        for (int j=0;j<=3;++j) for (const auto &p:g.at(j)) for (const auto &q:g.at(3-j)) {
            auto z=M(p,q);
            if (z.t) {
                ++first;
                assert(works(z,true));
                if (large(p)) assert(works(z,false));
                assert(further(z));
            } else if (large(p)) {
                ++next;
                assert(works(M(e,z),false));
            }
        }
        cout<<"bridges "<<first<<" inside leaf "<<next<<endl;
    }

    void nonbridges() const {
        long cut=0,single=0,several=0;
        for (int j:{0,1}) for (const auto &p:g.at(2-j)) if (p.t && large(p))
            for (const auto &q:g.at(j)) {
                auto z=obligatory(p,q);
                ++cut;
                assert(works(z,true));
                if (j==0 && !large(q)) {
                    ++single;
                    continue;
                }
                assert(works(z,false) && further(z));
            }
        for (const auto &p:g.small) if (p.t) assert(bound(p,moved,3)>=0);
        for (const auto &p:g.one) if (large(p) && p.t)
            for (const auto &q:g.zero) if (!q.t) {
                ++several;
                assert(further(lift_B(M(p,q),0)));
            }
        for (const auto &q:g.two) if (!q.t) assert(further(obligatory(M(e,q),e)));
        for (const auto &q:g.one) if (large(q)) assert(bound(q,two_moves,4)>=0);
        cout<<"cuts "<<cut<<" singleton "<<single<<" disconnected "<<several<<endl;
    }

    void leaves() const {
        for (const auto &s:g.three) {
            if (!s.t) assert(works(M(e,s),true));
            assert(bound(s,common,2)+5*s.t>=0);
        }
        long count=0,later=0;
        for (int i:{0,1}) for (const auto &d:g.at(i)) for (const auto &b:g.at(2-i)) if (!b.t) {
            ++count;
            auto u=M(e,lift_B(d,d.t)),v=M(e,b);
            auto z=M(M(e,u),v),w=M(M(e,v),u);
            if (square(max_v(z,w,z.t))>=0) continue;
            ++later;
            assert(i==1 && large(d));
            // The other root is an actual contact of d in B. It need
            // not be the parent of the second mandatory leaf.
            for (const auto &other:g.one) if (large(other)) {
                auto y=M(d,other);
                assert(works(M(e,lift_B(y,y.t)),false));
            }
        }
        cout<<"same parent "<<g.three.size()<<" different "<<count<<" second method "<<later<<endl;
    }
};
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    TwinInput g(argv[1]);
    Finish proof(g);
    proof.nonbridges();
    proof.leaves();
    proof.bridges();
}
