// 問題13。Intervals.md の手順で第34巡の実装から legacy.hpp を作る。
#define INTERVAL_AUDIT
#include "interval.hpp"
#include "legacy.hpp"

int main() {
    constexpr int n=interval::n;
    static_assert(n==24 && n==legacy::max_n);
    legacy::Checker old(n,true);
    interval::Stats bounded, unbounded, direct;
    array<int,n> first_failure{};
    int samples=0;
    // One stream per invocation: equal, cycles, surplus 0, surplus 1.
    for(int size:{1451,74,5841,20374}) {
        for(int i=1;i<=size;i+=1024) {
            int serial,alpha;
            interval::Mask white, flex;
            interval::Adj base, pairs;
            assert(cin>>serial>>alpha>>white>>flex);
            assert(i==serial && alpha==popcount(white) && 5<=alpha && alpha<=14);
            for(auto &v:base) assert(cin>>v);
            for(auto &v:pairs) assert(cin>>v);
            ++samples;

            // All optional edges, with and without the score bound.
            interval::Graph g(base,pairs,white,flex,bounded);
            interval::Graph h(base,pairs,white,flex,unbounded);
            h.use_bound=false;
            g.verify();
            h.verify();

            // Only mandatory edges. Decrease the budget until the first failure.
            interval::Graph now(base,pairs,white,flex,direct);
            now.g=base;
            now.extra={};
            old.required.row=base;
            old.prepare();
            old.goal=white|flex;
            for(int j=0;;j++) {
                assert(j<=n+n/5-alpha-1 && j<n);
                if(old.epoch>numeric_limits<legacy::Checker::Tag>::max()-4) {
                    fill(old.done.begin(),old.done.end(),0);
                    old.epoch=0;
                }
                old.epoch+=2;
                old.fewest=n*n;
                bool previous=old.probe(alpha+j);
                now.goal=alpha+j-n/5;
                bool current=now.search();
                assert(current==previous && (j>0 || current));
                if(!current) { ++first_failure[j]; break; }
            }
        }
    }
    cin>>ws;
    assert(cin.eof());
    cout<<"samples "<<samples<<" trials "<<old.trials;
    for(int j=1;j<n;j++) if(first_failure[j])
        cout<<"\nfirst-failure "<<j<<' '<<first_failure[j];
    cout<<"\ndirect-states "<<old.states<<' '<<direct.states;
    cout<<"\nbounded "<<bounded.calls<<' '<<bounded.states;
    cout<<"\nunbounded "<<unbounded.calls<<' '<<unbounded.states<<"\nverified\n";
}
