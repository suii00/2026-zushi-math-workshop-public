// Subdivision.md. Count all trees in classes by the number of black vertices.
#define SUBDIVISION_ONLY
#include "check_odd.cpp"

namespace {
bool improvement(const Table& t) {
    array<int,W> bonus{};
    for(int j=0;j<W;++j) {
        for(char c:words[j])
            bonus[j]+=4*((c=='U')-(c=='C'||c=='L'));
        if(t[j]!=missing && t[j]+bonus[j]>2)return true;
    }
    for(int j=W;j<N;++j) {
        auto [a,b]=slots[j-W];
        if(t[j]!=missing && t[j]+bonus[a]+bonus[b]>4)return true;
    }
    return false;
}
Choice parent(const Choice& x,int k) {
    return extend(pending(),close_black(x,k+1),k+1);
}
// A white root pending the pair with its parent is at white depth d.
// The root is attached as an unpaired white after all pairs are closed.
bool complete(Choice x,int k,int d) {
    assert(d>=1 && d<=2 && k+d>=15 && (k+d)%2==1);
    for(int i=1;i<d;++i)x=parent(x,k++);
    return improvement(join(one_white(),close_black(x,k+1),k+1));
}
void root(const Grid& r) {
    Count black=0,white=0;
    for(int a=0;a<=L+1;++a)for(int b=0;b<=L+1;++b) {
        if(a+b>=14 && (a+b)%2==0)
            for(const auto& x:r[0][a].open.members)
                for(const auto& y:r[0][b].white.members) {
                    assert(improvement(join(close_black(x.t,a+1),y.t,a+b+1)));
                    add_count(black);
                }
        if(a && b && a+b>=15 && (a+b)%2)
            for(const auto& x:r[0][a].white.members)
                for(const auto& y:r[0][b].black.members) {
                    assert(improvement(join(x.t,y.t,a+b)));
                    add_count(white);
                }
    }
    assert(black&&white);
    cout<<"black root "<<black<<" white split "<<white<<endl;
}
void first_branch(const Grid& r) {
    for(int d:{1,2}) {
        Count all=0,left=0;
        for(int a=1;a<=L+1;++a)for(int b=1;b<=L+1;++b) {
            int k=a+b;
            if(k+d<15 || (k+d)%2==0)continue;
            for(const auto& x:r[0][a].open.members)
                for(const auto& y:r[0][b].black.members) {
                    add_count(all);
                    if(complete(extend(x.t,y.t,k),k,d))continue;
                    assert(d==2 && (a==2 || b==2));
                    add_count(left);
                }
        }
        assert(all && (d==1 || left));
        cout<<"depth "<<d<<" split "<<all<<" left "<<left<<endl;
    }
}
// Beyond the split at 4, the path to the next white goes via a black.
// A further link is present when we test vertex 8.
void later(const Grid& r) {
    for(int d:{3,4}) {
        Count all=0;
        for(int a=1;a<=L+1;++a)for(int b=1;b<=L+1;++b) {
            int k=a+b;
            if(k+d+2<15 || (k+d)%2==0)continue;
            for(const auto& x:r[0][a].open.members)
                for(const auto& y:r[0][b].black.members) {
                    auto t=extend(x.t,y.t,k);
                    if(d==4)t=parent(t,k);
                    auto arm=close_black(t,k+d-2);
                    for(const auto& small:r[0][2].open.members) {
                        auto q=extend(small.t,arm,k+d);
                        assert(complete(q,k+d,2));
                        add_count(all);
                    }
                }
        }
        assert(all);
        cout<<"depth "<<d<<" split "<<all<<" left 0"<<endl;
    }
}
} // namespace

int main() {
    initialize_tables();
    Grid r;
    build(r);
    root(r);
    first_branch(r);
    later(r);
}
