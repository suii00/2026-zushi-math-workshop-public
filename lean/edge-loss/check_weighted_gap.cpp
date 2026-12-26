// Weight unmatched targets more heavily, after pushing them down the tree.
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
void stage(bool special){
    for(int round=1;;round++){
        size_t last=T.size();
        fill_n(triples,types,0);
        process(J,collect({Z}));
        process(Rt,collect({Ds}));
        reuse(A,{Rt});
        process(V,collect({Z}),Z);
        process(L,collect({B}));
        process(K,collect({B}),V);
        process(K,collect({B}),B,J);
        process(A,collect({Z}),K,L);
        process(X,collect({B}));
        process(A,collect({Z}),X);
        process(A,collect({Z}),Y);
        process(Y,collect({A,B}),A);
        process(B,collect({A,B}),J);
        if(special){
            process(O,collect({B}));
            process(Q,collect({A,B}),A);
            static int bare=save(go(O,{}));
            add(Ds,{bare});
            process(Ds,collect({B}),B,O);
            process(B,collect({A,B}),Q);
            process(Ds,collect({A,B}),Q);
        }
        reuse(Z,{B,Ds});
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

// No special edges. Start at an unmatched target without pushing
// it down. Other unmatched targets have already been processed.
void free_root(){
    const auto& all=P[B];
    map<int,int> cnt;
    auto test=[&](vector<int> r){
        int g=go(Rt,r,Root).gain();
        check(g>=-2);
        ++cnt[g];
    };
    for(int x:all){
        test({x});
        if(loop({x})>=0)continue;
        for(int y:all)if(x<=y&&loop({y})<0){
            test({x,y});
            if(loop({x,y})<0)for(int z:all)
                if(y<=z&&loop({z})<0&&loop({x,z})<0&&loop({y,z})<0)test({x,y,z});
        }
    }
    for(auto [g,c]:cnt)cout<<"free root "<<g<<" cases "<<c<<endl;
}

// The endpoint of the distinguished pair not starting empty
// must become vacant to accommodate removed child groups.
int side(const vector<int>& children){
    auto p=go(O,children,Branch,true);
    if(children.empty())for(int i=0;i<D;i++)for(int j=0;j<D;j++)
        if(i%W==0||j%W==0)p.cells[i*D+j]=none;
    return save(p);
}
int attempt(vector<int> x,int partner){
    x.insert(x.begin(),partner);
    return go(B,x,Root).gain();
}
int both(const vector<int>& x,int a,const vector<int>& y,int b){
    int v=attempt(y,a);
    if(x.size()<3)v=max(v,attempt(x,b));
    if(x.size()+y.size()==1){
        // Different initial holes in the two plays. S leaves a single
        // peg at an endpoint, UR leaves neither endpoint occupied.
        auto& t=T[(x.empty()?y:x)[0]];
        int z=t.cells[code("S")*D+code("UR")];
        if(z!=none)v=max(v,z-4+6);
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
    vector<int> ids;
    for(auto& x:sets)ids.push_back(side(x));
    int n=sets.size();
    map<int,int> count;
    for(int i=0;i<n;i++)for(int j=max(i,1);j<n;j++){
        int v=both(sets[i],ids[i],sets[j],ids[j]);
        check(v>=4);count[v]++;
    }
    cout<<"families "<<n<<endl;
    for(auto [v,c]:count)cout<<"gain "<<v<<" cases "<<c<<endl;

    // Both sides reduce to the empty family. Put back one
    // inclusion-minimal closed group containing a nonleaf.
    map<int,int> packs;
    int leaves=0;
    auto pack=[&](vector<int> x){
        int v=both(x,side(x),{},ids[0]);
        if(v<4){
            check(x.size()==1&&T[x[0]].tag==A&&T[x[0]].cells[0]!=none);
            ++leaves;
        }else ++packs[v];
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
    cout<<"leaf exceptions "<<leaves<<endl;
    for(auto [v,c]:packs)cout<<"group "<<v<<" cases "<<c<<endl;
}
int main(){
    square();
    stage(false);
    free_root();
    stage(true);
    test_pair();
}
