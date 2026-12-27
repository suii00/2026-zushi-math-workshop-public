#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>

namespace {
using namespace std;
using Mask = unsigned;
Mask bit(int i) {return 1u<<i;}
Mask lo(Mask s) {return s & -s;}
int pos(Mask s) {return countr_zero(s);}

struct Check {
    // Outside D are 0,1. x,y follow S. k+2 is a place holder for
    // an external peg adjacent to two arbitrary elements of D.
    int k, x, y, h, a, b;
    Mask adj[20]{}, full, dense;
    long cases=0, blocked=0, extra=0, fail=0;
    vector<int> mark;
    int stamp=0;
    bool trace;
    vector<array<int,3>> path;
    void edge(int i,int j) {adj[i]|=bit(j); adj[j]|=bit(i);}
    void erase(int i,int j) {adj[i]&=~bit(j); adj[j]&=~bit(i);}
    bool solve(Mask p, int born, bool extended) {
        auto &m=mark[((k+1)*p+born)*2+extended];
        if (m==stamp) return false;
        assert(popcount(p)>=2);
        if (popcount(p)==2) return (extended || (bit(h)&p)) && (adj[pos(p)]&p);
        for (Mask z=p;z;z-=lo(z)) {
            int j=pos(z);
            for (Mask u=adj[j]&p;u;u-=lo(u)) {
                for (Mask v=adj[j]&~p;v;v-=lo(v)) {
                    Mask to=p^bit(j)^lo(u)^lo(v);
                    if (j==h && !((lo(u)|lo(v))&bit(born))) continue;
                    int next=pos(v)==h?j:to&bit(h)?born:k;
                    if (solve(to,next,extended || pos(u)==h)) {
                        path.push_back({pos(u),j,pos(v)});
                        return true;
                    }
                }
                if (pos(u)==h && (dense&bit(j)) && solve(p^bit(j),j,true)) {
                    path.push_back({h,j,h}); // transfer to a fresh point
                    return true;
                }
            }
        }
        m=stamp;
        return false;
    }
    bool open() {
        ++stamp;
        path.clear();
        int start=x;
        if (!solve(full|bit(x),k,k<9)) {
            start=y;
            if (!solve(full|bit(y),k,k<9)) return false;
        }
        if (trace) {
            cout<<"path "<<k<<" "<<a<<" "<<b<<" "<<start;
            for (int i=0;i<k+5;i++) if (i!=h)
                cout<<" "<<(adj[i]&~bit(h));
            for (auto p=path.rbegin();p!=path.rend();++p)
                cout<<" "<<(*p)[0]<<" "<<(*p)[1]<<" "<<(*p)[2];
            cout<<"\n";
        }
        return true;
    }
    void test() {
        cases++;
        if (open()) return;
        blocked++;
        if (a<2 || b<2) {fail++;return;}
        for(int i=0;i<k;i++)for(int j=i+1;j<k;j++) {
            if(i==a && j==b) continue;
            extra++;
            bool present=(adj[i]&bit(j))!=0;
            if (!present) edge(i,j);
            if (!open()) fail++;
            if (!present) erase(i,j);
        }
    }
    void connect(int next) {
        Mask r=dense;
        for (Mask old=0;old!=r;) {
            old=r;
            for (Mask p=r;p;p-=lo(p)) r|=adj[pos(p)];
        }
        if ((r&full)==full) {test();return;}
        for (int i=0;i<2;i++) if (!(r&bit(i))) {
            for (int j=0;j<next;j++) if (j!=h && (r&bit(j))) {
                edge(i,j);connect(next);erase(i,j);
                if (j>=k) continue;
                edge(j,next); edge(i,next);
                connect(next+1);
                erase(j,next);erase(i,next);
            }
        }
    }
    void run(int d,int outside,bool verbose) {
        trace=verbose;
        k=d+2; x=k; y=k+1; h=k+2; full=bit(k)-1; dense=full-3;
        a=outside?0:2; b=outside==2?1:outside?2:3;
        mark.resize((k+1)*bit(k+6));
        for (int i=2;i<k;i++) edge(i,h);
        edge(a,b);edge(x,a);edge(y,b);edge(x,y);
        connect(h+1);
        if (outside==2) {
            // The entire square can be reached through x or y.
            for (int i=2;i<k;i++) for (int j=x;j<=y;j++) {
                edge(i,j);test();erase(i,j);
            }
        }
        cout<<d<<" "<<outside<<" "<<cases<<" "<<blocked<<" "
            <<extra<<" "<<fail<<endl;
        assert(fail==0);
    }
};
}
int main(int argc,char **) {
    for (int d=4;d<=7;d++) for (int c=0;c<=2;c++) Check{}.run(d,c,argc>1);
}
