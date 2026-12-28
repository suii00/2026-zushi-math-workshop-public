#pragma once
// Local play on a small graph incident to a single root of an unknown board.
// An optional vertex of the small graph can have additional edges into the
// other board. Reserve their terminal repair. See MandatoryEntry.md.
#include <bit>

namespace {
struct RootPatch {
    int n,root,ports=0,repair;
    bool pair_repair;
    vector<int> adj;
    int tab[S][S];

    RootPatch(int order,int x,const vector<pair<int,int>> &edges,
              const vector<int> &contacts,int removed=-1,bool joint=false)
        : n(order),root(1<<x),repair(removed<0?0:1<<removed),
          pair_repair(joint),adj(order) {
        assert(1<=n && n<=10 && 0<=x && x<n && removed<n);
        for (auto [a,b]:edges) {
            assert(0<=a && a<n && 0<=b && b<n && a!=b);
            adj[a]|=1<<b;
            adj[b]|=1<<a;
        }
        for (int a:contacts) {
            assert(0<=a && a<n);
            ports|=1<<a;
        }
        if (pair_repair) {
            assert(n==3 && root==1 && ports==4 && !repair);
            assert(adj==vector<int>({6,1,1}));
        }
        for (auto &row:tab) for (auto &v:row) v=missing;
        for (int i=0;i<W;++i)
            for (const auto &w:expand(words[i],8))
                for (int j=0;j<W;++j) record(i,w,j);
    }

    // Mask s is independent on the small graph. The other endpoint of
    // every retained edge across the cut is the same vertex.
    void finish(int i,int j,int s) {
        for (int star=0;star<=!(root&s);++star) {
            for (int empty=!!(s&ports);empty<=1;++empty) {
                int cost=0;
                if (pair_repair) {
                    // TwoContacts.md. Vertices 1 and 2 share the root.
                    // At most one omitted edge out of vertex 2 enters
                    // the other board. They can be repaired together.
                    int held=popcount(static_cast<unsigned>(s&6));
                    if (held) cost=held==1 && !star ? 1 : 2;
                }
                if (s&repair) {
                    cost=2;
                    // A colliding peg in the other board can jump over
                    // the reserved vertex to a safe local neighbor.
                    for (int k=0;k<n;++k) if (adj[k]&repair) {
                        assert(!(s&(1<<k)));
                        if (!(adj[k]&s&~repair) && (empty || !(ports&(1<<k)))
                            && (!star || root!=(1<<k))) cost=1;
                    }
                }
                auto &cell=tab[2*j+star][2*i+empty];
                cell=max(cell,n+5*(popcount(static_cast<unsigned>(s))-cost));
            }
        }
    }

    // i indexes an input word with expansion w at the unknown root.
    // j indexes the exact output word at the local root.
    void record(int i,const string &w,int j) {
        const auto &d=words[j];
        vector<array<int,3>> todo{{0,0,(1<<n)-1}};
        vector<bool> seen((w.size()+1)*(d.size()+1)*(1<<n));
        while (!todo.empty()) {
            auto [a,b,s]=todo.back();
            todo.pop_back();
            size_t id=((a*(d.size()+1)+b)<<n)|s;
            if (seen[id]) continue;
            seen[id]=true;
            char u=a==int(w.size())?0:w[a],v=b==int(d.size())?0:d[b];
            auto add=[&](int x,int y,int t){todo.push_back({a+x,b+y,s^t});};
            bool independent=true;
            for (int k=0;k<n;++k) {
                int p=1<<k;
                if (!(s&p)) {
                    if ((p&ports) && u=='U') add(1,0,p);
                    if (p==root && v=='C') add(0,1,p);
                    continue;
                }
                int heads=s&adj[k],ends=adj[k]&~s;
                if (heads) independent=false;
                for (int h=heads;h;h&=h-1) for (int e=ends;e;e&=e-1)
                    add(0,0,p|(h&-h)|(e&-e));
                if (p&ports) {
                    if (u=='C') for (int h=heads;h;h&=h-1) add(1,0,p|(h&-h));
                    if (u=='D') {
                        for (int e=ends;e;e&=e-1) add(1,0,p|(e&-e));
                        for (int e=ports&~s;e;e&=e-1) add(1,0,p|(e&-e));
                    }
                    if (u=='L') add(1,0,p);
                }
                if (p!=root) continue;
                if (v=='D') add(0,1,p);
                if (v=='U' || v=='L') {
                    for (int e=(v=='U'?heads:ends);e;e&=e-1) add(0,1,p|(e&-e));
                    if ((ports&p) && ((v=='U' && u=='D') || (v=='L' && u=='C')))
                        add(1,1,p);
                }
            }
            if (!u && !v && independent) finish(i,j,s);
        }
    }

    // delta = independence number of the result minus that of the input.
    Profile use(const Profile &v,int delta,int bit) const {
        Profile z;
        z.t=bit;
        for (int i=0;i<S;++i) for (int j=0;j<S;++j)
            if (tab[i][j]!=missing && v.v[j]!=missing)
                z.v[i]=max(z.v[i],v.v[j]+tab[i][j]-5*delta);
        for (int i=0;i<N;++i) for (int j=S;j<N;++j) if (v.v[j]!=missing) {
            auto [a,b]=i<S?pair{i,i}:slots[i-S];
            auto [x,y]=slots[j-S];
            for (int turn:{0,1}) {
                if (turn) swap(x,y);
                if (tab[a][x]==missing || tab[b][y]==missing) continue;
                int val=v.v[j]+tab[a][x]+tab[b][y]-10*delta;
                if (i<S) val=(val+(val>0))/2;
                z.v[i]=max(z.v[i],val);
            }
        }
        z.normalize();
        return z;
    }
};
} // namespace
