// Four points. A is either the entrance or the last child.
Table vertex(int f,int e) {
    Table t;
    t.fill(missing);
    t[0]=t[3]=f; t[1]=e; clip(t);
    return t;
}
// Context i = hole(A) + 2 * hole(B). For each i<j, store ordered
// two-word sums for the two contexts in that order.
struct Four {
    array<Table,4> t;
    array<array<int,R>,6> mix;
    bool star;
};
int key(int i,int j) {
    assert(0<=i && i<j && j<4);
    return i==0?j-1:(i==1?j+1:5);
}
bool weak(const Four& a,const Four& b) {
    if (a.star!=b.star) return false;
    for(int i=0;i<4;i++) if(!weak(a.t[i],b.t[i]))return false;
    for(int i=0;i<6;i++)for(int k=0;k<R;k++)if(a.mix[i][k]>b.mix[i][k])return false;
    return true;
}
Family<Four> paths;
using Row=array<int,16>;
Row scores(int low,bool star) {
    Row f;
    f.fill(missing);
    for(int i=1;i<16;i++) {
        int num=0;for(int j=i;j;j&=j-1)++num;
        if(low<0) {
           // Path A-B-C-D or star centered at C.
           bool ok=(star?(i&11)!=11:num<=2||i==7||i==14);
           f[i]=ok?0:-4;
        } else {
           f[i]=-2;
           if((num==1 && !(low&i)) || (num==2 && (low&i)))f[i]=2;
           if(star && (i&11)==11)f[i]=-6;
        }
    }
    return f;
}
Four start_four(const Choice& p,bool star,int low) {
    // Child D has type I. Only empty, DC, D on the single vertex C.
    auto f=scores(low,star);
    Four a;
    a.star=star;
    for(int i=0;i<4;i++)a.t[i]=p.close(vertex(f[i],f[i+4]),vertex(f[i+8],f[i+12]),0,0);
    static const auto use=[]() {
        vector<Triple> v;
        for(auto t:single_rules)if(t[1]==0||t[1]==1||t[1]==3)v.push_back(t);
        return v;
    }();
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        auto& z=a.mix[key(i,j)];
        z=Choice(a.t[i],a.t[j]).mix;
        for(auto [o,b,c]:use)for(auto [u,d,e]:use){
            int at=ord[o][u],below=ord[c][e];
            if(at<0||below<0)continue;
            for(int r:{0,1})for(int l:{0,1}){
                int gain=both(f[i+(b==1?4:0)+8*r],f[j+(d==1?4:0)+8*l]);
                int sub=r==l?(r?p.y:p.x)[unordered_slot(below)]:p.mix[r?ord[e][c]:below];
                if(r==l && below<W)sub=both(sub,sub);
                z[at]=max(z[at],both(gain,sub));
            }
        }
    }
    return a;
}
Four append_four(const Four& a,const Table& t) {
    Four b;
    b.star=a.star;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        Choice q(a.t[i],a.t[j]);
        q.mix=a.mix[key(i,j)];
        auto z=q.append(t);
        b.t[i]=z.x;
        b.t[j]=z.y;
        b.mix[key(i,j)]=z.mix;
    }
    return b;
}
// For coincident words in a single context we must count the score twice.
int joint(const Four& a,int i,int j,int c,int d) {
    int k=ord[c][d];
    if(k<0)return both(a.t[i][c],a.t[j][d]);
    if(i==j) {
        if(k<W)return both(a.t[i][c],a.t[j][d]);
        return a.t[i][unordered_slot(k)];
    }
    return i<j?a.mix[key(i,j)][k]:a.mix[key(j,i)][ord[d][c]];
}
// Add B above C. Only hole(A) remains as a condition.
Choice wrap_path(const Four& a) {
    auto v=vertex(0,missing),w=vertex(missing,0);
    auto out=[&](int i){
        Choice q(a.t[i],a.t[i+2]);
        q.mix=a.mix[key(i,i+2)];
        return q.close(v,w,0,0);
    };
    Choice p(out(0),out(1));
    static const auto use=[]() {
        vector<Triple> v;
        for(auto t:single_rules)if(t[1]==0||t[1]==1||t[1]==3)v.push_back(t);
        return v;
    }();
    for(auto [o,b,c]:use)for(auto [u,d,e]:use){
        int at=ord[o][u];
        if(at>=0)p.mix[at]=max(p.mix[at],joint(a,b==1?2:0,d==1?3:1,c,e));
    }
    return p;
}
// B with its children is now a second child of C. For single contexts
// use both choices of B's end state; also compare different A conditions.
Choice wrap_star(const Four& a,const Choice& q) {
    auto out=[&](int i) {
        auto z=q.close(a.t[i],a.t[i+2],0,0);
        for(auto [k,b,c,d,e,o]:cross){
            int v=both(joint(a,i,i+2,b,c),q.mix[o]);
            if(v!=missing){
                int t=unordered_slot(k);
                z[t]=max(z[t],k<W?ceil_half(v):v);
            }
        }
        clip(z);
        return z;
    };
    Choice p(out(0),out(1));
    for(auto [k,b,c,d,e,o]:cross) for(int r:{0,1})for(int l:{0,1}){
        int sub=both((r?q.y:q.x)[d],(l?q.y:q.x)[e]);
        if(r!=l)sub=q.mix[r?ord[e][d]:o];
        else if(o>=W)sub=(r?q.y:q.x)[unordered_slot(o)];
        p.mix[k]=max(p.mix[k],both(joint(a,2*r,1+2*l,b,c),sub));
    }
    return p;
}
