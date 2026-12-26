// Test all boundary words directly, including a second join over both
// boundary vertices. See CactusRoutes, CactusFork, CactusGraft and CactusMeeting.
#define main check_cactus_fork_program
#include "check_cactus_fork.cpp"
#undef main
#include "cactus_strip.hpp"
#include "cactus_three_marks.hpp"
#include "cactus_panel.hpp"
#include <bit>
#include <stdexcept>

namespace {
struct Board {
    int n=0;
    vector<pair<int,int>> edges;
    vector<int> ends;
    int apex=0; // forbidden bit in alpha, charged two moves when occupied

    int path(int len) {
        int x=n;
        for (int i=1;i<len;++i) edges.emplace_back(x+i-1,x+i);
        n+=len;
        return x;
    }

    // Use the whole graph at every letter. The in-between closure has
    // no dependence on the order in which the pieces were assembled.
    Profile exact() const {
        using Reach=vector<unsigned char>;
        vector<vector<int>> adj(n);
        const int full=(1<<n)-1;
        int boundary=0;
        for (int i:ends) boundary|=1<<i;
        Reach stable(full+1,1);
        for (auto [i,j]:edges) {
            adj[i].push_back(j);
            adj[j].push_back(i);
            for (int s=0;s<=full;++s) if ((s>>i)&(s>>j)&1) stable[s]=0;
        }
        int alpha=0, without=0;
        for (int s=0;s<=full;++s) if (stable[s] && !(s&apex)) {
            int count=popcount(unsigned(s));
            alpha=max(alpha,count);
            if (!(boundary&s)) without=max(without,count);
        }
        vector<vector<int>> moves(full+1);
        for (int s=0;s<=full;++s)
            for (int j=0;j<n;++j) if ((s>>j)&1)
                for (int i:adj[j]) if ((s>>i)&1)
                    for (int k:adj[j]) if (!((s>>k)&1))
                        moves[s].push_back(s^(1<<i)^(1<<j)^(1<<k));
        vector<int> order;
        for (int s=0;s<=full;++s) order.push_back(s);
        sort(order.begin(),order.end(),[](int a,int b){
            return popcount(unsigned(a))>popcount(unsigned(b));
        });
        auto close=[&](Reach &v) {
            for (int s:order) if (v[s]) for (int t:moves[s]) v[t]=1;
        };
        map<string,Reach> at;
        Reach initial(full+1);
        initial[full]=1;
        close(initial);
        at[""]=initial;
        Profile out;
        out.t=min(1,alpha-without);
        for (int i=0;i<W;++i) {
            string p;
            for (char c:words[i]) {
                if (!at.contains(p+c)) {
                    Reach v(full+1);
                    for (int s=0;s<=full;++s) if (at.at(p)[s]) for (int x:ends) {
                        int root=1<<x;
                        if (c=='C' && !(s&root)) v[s|root]=1;
                        if (!(s&root)) continue;
                        if (c=='D') v[s^root]=1;
                        for (int y:adj[x]) {
                            int a=1<<y;
                            if ((c=='U' && (s&a)) || (c=='L' && !(s&a))) v[s^root^a]=1;
                        }
                    }
                    close(v);
                    at[p+c]=std::move(v);
                }
                p+=c;
            }
            const auto &v=at.at(p);
            for (int s=0;s<=full;++s) if (v[s] && stable[s]) {
                int f=n+5*(int(popcount(unsigned(s)))-2*!!(s&apex)-alpha);
                out.v[2*i]=max(out.v[2*i],f);
                if (!(s&boundary)) out.v[2*i+1]=max(out.v[2*i+1],f);
            }
        }
        out.normalize();
        return out;
    }
};

void compare(const Profile &lower,const Board &board) {
    if (!weaker(lower,board.exact())) throw runtime_error("invalid boundary estimate");
}

// The optional contact is the first point of an even path. A single
// apex is kept in the move graph and omitted only in the benchmark.
void forks(const array<Profile,5> &line) {
    int tested=0,joined=0;
    for (int l:{1,3}) for (int r:{1,3}) {
        const Arcs arms(l,r);
        for (int i:{2,4}) for (int j:{2,4}) {
            Board b;
            int x=b.path(i),y=b.path(j),p=b.path(1),a=b.path(l),c=b.path(r);
            b.apex=1<<p;
            b.edges.insert(b.edges.end(),{{x,p},{y,p},{x,a},{y,c}});
            b.ends={a+l-1,c+r-1};
            const auto z=arms.use(line[i],line[j]);
            compare(z,b);
            ++tested;
            int hub=b.path(1);
            for (int v:b.ends) b.edges.emplace_back(hub,v);
            b.ends={hub};
            compare(merge_at_root(line[1],z),b);
            ++joined;
        }
    }
    // CactusMeeting. The apex occupies the left boundary instead of
    // the midpoint. The second input need not have bit zero.
    const Arcs arch(1,1,true);
    int bridges=0;
    for (int i:{2,4}) for (int j:{1,2,3,4}) {
        Board b;
        int x=b.path(i),y=b.path(j),p=b.path(1),a=b.path(1),c=b.path(1);
        b.apex=1<<p;
        b.edges.insert(b.edges.end(),{{p,x},{x,a},{a,y},{y,c}});
        b.ends={p,c};
        auto z=arch.use(line[i],line[j]);
        compare(z,b);
        for (int r=1;r<=3;++r) {
            Board v=b;
            int hub=v.path(r);
            for (int t:v.ends) v.edges.emplace_back(hub,t);
            v.ends={hub};
            compare(merge_at_root(line[r],z),v);
            ++bridges;
        }
    }
    cout<<"endpoint joins "<<bridges<<'\n';
    cout<<"forks "<<tested<<" joined "<<joined<<'\n';
}
} // namespace

int main() {
    (void)check_cactus_all; // This local test only needs the shared rules.
    build_rules();
    pair_rules();
    OneVertex hub(false),half(true);
    Corners corners;
    Twin twin;
    array<Profile,5> line;
    for (int i=1;i<=4;++i) {
        Board b;
        b.ends={b.path(i)};
        line[i]=b.exact();
    }
    int base=0,bridged=0,simultaneous=0;
    auto attach=[&](const Board &b,const Profile &p) {
        compare(p,b);
        ++base;
        if (b.n>=11) return;
        Board v=b;
        int x=v.path(1);
        for (int i:b.ends) v.edges.emplace_back(i,x);
        v.ends={x};
        compare(merge_at_root(line[1],p),v);
        ++bridged;
        for (int r=1;r<=3 && v.n+r<=11;++r) {
            Board w=v;
            int y=w.path(r);
            w.edges.emplace_back(x,y);
            compare(hub.use(line[r],p),w);
            ++simultaneous;
        }
    };
    for (int i=1;i<=4;++i) for (int j=1;j<=4;++j) {
        Board edge;
        int x=edge.path(i),y=edge.path(j);
        edge.ends={x,y};
        edge.edges.emplace_back(x,y);
        attach(edge,both(line[i],line[j]));
        for (int k=1;k<=4 && i+j+k<=11;++k) {
            Board square;
            int a=square.path(i),v=square.path(k),b=square.path(j);
            square.edges.emplace_back(a,v);
            square.edges.emplace_back(v,b);
            square.ends={a,b};
            attach(square,corners.use(line[i],line[j],line[k]));
            if (i==1) attach(square,half.use(line[k],line[j]));
            if (i==1 && j==1) attach(square,twin(line[k]));
        }
    }
    for (int n:{3,4,5}) {
        Strip strip(n);
        for (int k:{1,3}) for (int m:{0,1,2}) {
            Board b;
            int path=b.path(n),leaf=b.path(k);
            b.edges.emplace_back(path+2,leaf);
            auto q=line[k];
            if (m) {
                int second=b.path(m);
                b.edges.emplace_back(path+2,second);
                b.edges.emplace_back(leaf,second);
                q=both(q,line[m]);
            }
            if (!q.t) throw runtime_error("mandatory strip input expected");
            b.ends={path,path+n-1};
            attach(b,strip(q));
        }
    }
    cout<<"boundary "<<base<<" joined "<<bridged<<" simultaneous "<<simultaneous<<'\n';
    forks(line);
    // CactusFourMarks. Test both special blocks and their attachments
    // to an ordinary path using the full game, including all apex edges.
    auto marks=[&](Board b,const Profile &z) {
        compare(z,b);
        for (int k=1;k<=4;++k) {
            Board v=b;
            int u=v.path(k);
            for (int i:b.ends) v.edges.emplace_back(i,u);
            v.ends={u};
            compare(merge_at_root(line[k],z),v);
        }
    };
    Ring ring;
    for (int k=1;k<=4;++k) {
        Board b;
        int a=b.path(k),x=b.path(1),y=b.path(1),p=b.path(1);
        b.ends={x,y};
        b.apex=1<<p;
        b.edges.insert(b.edges.end(),{{x,a},{a,y},{y,p},{p,x}});
        marks(b,ring(line[k]));
    }
    Board five;
    five.n=5;
    five.ends={0,2};
    five.apex=1<<3;
    five.edges={{0,1},{1,2},{0,3},{3,4},{4,1}};
    marks(five,five_marks());
    cout<<"three-mark blocks 5 joined 20"<<'\n';
    // CactusOptional. A path with two or three attached rooted
    // components. Test the exposed pair and the result of a root join.
    int tested=0;
    auto test=[&](int n,int i,int j,int k=-1) {
        Panel p(n,i,j,k);
        for (int a=1;a<=3;a++) for (int d=1;d<=3;d++) for (int c=1;c<=(k<0?1:3);c++) {
            Board b;
            b.path(n);
            auto on=[&](int x,int r) {
                if (r>1) b.edges.emplace_back(x,b.path(r-1));
            };
            on(i,a);
            on(j,d);
            if (k>=0) on(k,c);
            b.ends={0,n-1};
            auto v=p.use(line[a],line[d],k<0?nullptr:&line[c]);
            compare(v,b);
            int root=b.path(1);
            for (int x:b.ends) b.edges.emplace_back(x,root);
            b.ends={root};
            compare(merge_at_root(line[1],v),b);
            ++tested;
        }
    };
    for (int n=4;n<=6;n++)
        for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) test(n,i,j);
    test(5,0,2,4);
    cout<<"paths "<<tested<<" joined "<<tested<<'\n';
}
