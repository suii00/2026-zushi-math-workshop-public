// Alternating paths from both sides of a matching edge. See Active.md.
#define CHECK_THREE_SCORE
#define CHECK_ACTIVE
#define CHECK_GAP
#define CHECK_WEIGHTED_GAP
#include "check_konig_half.cpp"

void reuse(int q,initializer_list<int> tags){
    for(int i:collect(tags)){
        Table z=T[i];
        check(role(z.tag,0)==role(q,0));
        z.tag=q;z.decomp.clear();
        if(any_of(P[q].begin(),P[q].end(),[&](int j){return z.above(T[j]);}))continue;
        erase_if(P[q],[&](int j){return T[j].above(z);});
        P[q].push_back(save(z));
    }
}

// First close the rules without special edges. Then extend that
// collection, verifying every rule again with the extra choices.
void stage(int step){
    for(int round=1;;round++){
        size_t last=T.size();
        fill_n(triples,types,0);
        process(J,collect({Z}));
        process(Jm,collect({Zm}));
        process(Jr,collect({Zr}));
        process(Rt,collect({Ds}));
        reuse(A,{Rt,Ar});
        reuse(Ar,{M});
        process(L,collect({B}));
        process(Lm,collect({Bm}));
        process(Lr,collect({Br}));
        process(M,collect({Z}),Zr,Lm);
#ifdef CHECK_FORK
        if(step==5){
            process(V,collect({Z}),Z,Z);
            process(V,{},K);
            process(K,collect({B}),V);
            process(M,collect({Z}),K,Lm);
        }
#else
        process(Le,collect({Bm}));
        process(M,collect({Z}),Z,Le);
#endif
        process(Ar,collect({Z}),Z,Lm);
        process(Ar,collect({Zr}),Zr,Lr);
        process(A,collect({Zm}),Zm,L);
        process(X,collect({B}));
        process(Xm,collect({Bm}));
        process(Xr,collect({Br}));
        process(M,collect({Z}),Xm);
        process(Ar,collect({Zr}),Xr);
        process(A,collect({Zm}),X);
        process(Y,collect({A,B}),A);
        process(Ym,collect({M,Bm}),M);
        process(Yr,collect({Ar,Br}),Ar);
        process(M,collect({Z}),Ym);
        process(Ar,collect({Zr}),Yr);
        process(A,collect({Zm}),Y);
        process(Bm,collect({A,B}),Jm);
        process(Br,collect({Ar,Br}),Jr);
        process(B,collect({M,Bm}),J);
        if(step){
            process(O,collect({B}));
            process(Om,collect({Bm}));
            process(Or,collect({Br}));
            if(step>=2){
                process(Q,collect({A,B}),A);
                process(B,collect({M,Bm}),Q);
            }
            static int bare=save(go(Om,{}));
            static bool initial=true;if(initial){add(Ds,{bare});initial=false;}
            if(step>=4){
                process(Ds,collect({B}),B,Om);
                process(Z,collect({Bm}),Bm,O);
                process(Zr,collect({Br}),Br,Or);
            }
            if(step>=3){
                process(Qm,collect({M,Bm}),M);
                process(Id,collect({A,B}),Qm);
                process(Qr,collect({Ar,Br}),Ar);
                process(Br,collect({Ar,Br}),Qr);
                reuse(Ds,{Id});
                reuse(Bm,{Id});
            }
        }
        reuse(Br,{Bm});
        reuse(B,{Br});
        reuse(Zm,{Bm,Ds});
        reuse(Zr,{Br,Ds});
        reuse(Z,{B,Zr});
        if(T.size()!=last)continue;
        cout<<"rounds "<<round<<" adopted "<<retained<<" by split "<<split_tables<<endl;
        long long n=0;
        for(int q=0;q<types;q++){
            cout<<name(q)<<" tables "<<P[q].size()<<" triples "<<triples[q]<<" inputs";
            for(long long v:tested[q]){n+=v;cout<<" "<<v;}
            cout<<endl;
        }
        cout<<"inputs "<<n<<endl;
        break;
    }
}


// Several copies of an arbitrary rooted branch facing an empty point.
void copies(){
    int cnt[4]={};
    for(int i:collect({A,B})){
        if(loop({i})>=0)++cnt[1];
        else if(loop({i,i})>=0)++cnt[2];
        else{check(loop({i,i,i})>=0);++cnt[3];}
    }
    for(int j=1;j<=3;j++)cout<<"copies "<<j<<" cases "<<cnt[j]<<endl;
}

using Kids=vector<int>;
// Projection at the vacant endpoint. Child zero is the other
// endpoint. Its edge cannot be used for a reservation.
Table rootproj(const Kids& x){
    Table a(B);
    if(x.size()>2)return a;
    int k=x.size();
    vector<Record> good;
    for(auto& r:scripts(k+1,Root)[1]){
        if(r.child[0]>=W)continue;
        bool ok=true;
        for(int i=0;i<k;i++){
            auto& t=T[x[i]];int c=r.child[i+1];
            if(c>=W&&role(t.tag,0)){ok=false;break;}
            bool found=false;for(int j=0;j<D;j++)if(t.cells[c*D+j]!=none||t.cells[j*D+c]!=none)found=true;
            if(!found){ok=false;break;}
        }
        if(ok)good.push_back(r);
    }
    for(auto& r:good)for(auto& s:good){
        int z=scoreScale*(r.value+s.value);bool ok=true;
        for(int i=0;i<k;i++){
            int h=T[x[i]].cells[s.child[i+1]*D+r.child[i+1]];
            if(h==none){ok=false;break;}
            z+=h;
        }
        if(ok){
            int& c=a.cells[r.child[0]*D+s.child[0]];
            c=max(c,z);
        }
    }
    return a;
}

struct Side{
    Table up,down;
    explicit Side(const Kids& x):up(go(O,x,Branch,true)),down(rootproj(x)){
        for(int w:{0,W})for(int i=0;i<D;i++)up.cells[w*D+i]=up.cells[i*D+w]=none;
    }
};
int join(const Table& up,const Table& down){
    int v=none;
    for(int i=0;i<W;i++)for(int j=0;j<W;j++)
        if(up.cells[i*D+j]!=none&&down.cells[j*D+i]!=none)
            v=max(v,up.cells[i*D+j]+down.cells[j*D+i]);
    return v;
}
int both(const Kids& x,const Side& a,const Kids& y,const Side& b){
    int v=max(join(a.up,b.down),join(b.up,a.down));
    if(x.size()+y.size()==1){
        // Different initial holes in the two plays. S leaves a single
        // peg at an endpoint, UR leaves neither endpoint occupied.
        auto& t=T[(x.empty()?y:x)[0]];
        int z=t.cells[code("S")*D+code("UR")];
        if(z!=none)v=max(v,z-6+8);
    }
    return v;
}
void test_pair(){
    auto all=collect({A,B});
    vector<vector<int>> sets={{}};
    for(int i:all)if(loop({i})<0){
        sets.push_back({i});
        for(int j:all)if(i<=j&&loop({j})<0&&loop({i,j})<0)
            sets.push_back({i,j});
    }
    vector<Side> ids;
    for(auto& x:sets)ids.emplace_back(x);
    int n=sets.size();
    map<int,int> count;
    for(int i=0;i<n;i++)for(int j=max(i,1);j<n;j++){
        int v=both(sets[i],ids[i],sets[j],ids[j]);
        check(v>=2);count[v]++;
    }
    cout<<"families "<<n<<endl;
    for(auto [v,c]:count)cout<<"gain "<<v<<" cases "<<c<<endl;

    // Both sides reduce to the empty family. Put back one
    // inclusion-minimal closed group containing a nonleaf.
    map<int,int> packs;
    int leaves=0;
    auto pack=[&](vector<int> x){
        int v=both(x,Side(x),{},ids[0]);
        if(v<0){
            check(x.size()==1&&T[x[0]].tag==A&&T[x[0]].cells[0]!=none);
            ++leaves;
        }else {
            check(v>=8);
            ++packs[v];
        }
    };
    for(int i:all){
        if(loop({i})>=0){pack({i});continue;}
        for(int j:all)if(i<=j&&loop({j})<0){
            if(loop({i,j})>=0){pack({i,j});continue;}
            for(int k:all)if(j<=k&&loop({k})<0&&loop({k,i})<0&&loop({k,j})<0){
                check(loop({i,j,k})>=0);
                pack({i,j,k});
            }
        }
    }
    check(leaves==1);
    cout<<"leaf exceptions "<<leaves<<endl;
    for(auto [v,c]:packs)cout<<"group "<<v<<" cases "<<c<<endl;
}
#if !defined(CHECK_FIXED_HOLE) && !defined(CHECK_MARGIN)
int main(){
    for(int i=0;i<=4;i++)stage(i);
#ifdef CHECK_FORK
    stage(5);
#endif
    copies();
    test_pair();
}
#endif
