// SimplicialPairs.md. A clique of endpoints at h is reduced to a
// triangle. The two endpoints are interchangeable until the final
// reservation, when the simplicial endpoint is chosen.
#define CHECK_ADJACENT_GAPS
#include "check_one_gap.cpp"

namespace simplicial_pairs {
using Values=array<int,D>;

Values terminal(bool opening){
    Values a;
    a.fill(none);
    for(int i=opening?0:1;i<W;i++)for(int k=opening?1:2;k<=2;k++){
        int p=k;
        for(char c:words[i]){
            if(c=='S'&&p>0)--p;
            else if(c=='R'&&p<2)++p;
            else if(c=='U'&&p==2)p=0;
            else if(c=='D'&&p==1)continue;
            else{p=-1;break;}
        }
        if(p<0)continue;
        a[i]=max(a[i],-4*p);
        if(p)a[i+W]=max(a[i+W],-4*p+2);
    }
    return a;
}
int pair_id(bool opening){
    auto a=terminal(opening);
    Table t(B);
    for(int i=0;i<D;i++)for(int j=0;j<D;j++)
        if(a[i]!=none&&a[j]!=none)t.cells[i*D+j]=a[i]+a[j];
    return save(t);
}
Kids first(int i,Kids g){
    g.insert(g.begin(),i);
    return g;
}

void branches(){
    int o=pair_id(false);
    square();
    for(int round=1;;round++){
        auto before=T.size();
        process(J,collect({B}));
        process(A,collect({B}));
        process(V,collect({B}),B);
        process(L,collect({B}));
        process(K,collect({B}),V);
        process(K,collect({B}),B,J);
        process(A,collect({B}),K,L);
        process(X,collect({B}));
        process(A,collect({B}),X);
        process(A,collect({B}),Y);
        process(Y,collect({A,B}),A);
        process(B,collect({A,B}),J);
        // An attachment always has its own triangle, and never
        // asks for the X bonus on its ordinary matching edge.
        for(auto& t:extras(P[B])){
            auto g=first(o,t);
            add(A,g);
            add(J,g);
            for(int i:P[L])add(A,first(i,g));
            for(int i:P[Y])add(A,first(i,g));
        }
        if(T.size()==before){
            long long inputs=0;
            cout<<"rounds "<<round<<" sizes";
            for(int q=0;q<types;q++){
                cout<<" "<<P[q].size();
                for(auto x:tested[q])inputs+=x;
            }
            cout<<" inputs "<<inputs<<" splits "<<split_tables<<endl;
            break;
        }
    }
}

// With a single remaining mate, project the whole triangle, including
// h. The child word is the one read on the edge to the mate.
Values opening_with_mate(){
    set<array<int,4>> seen;
    Values best;
    best.fill(none);
    auto visit=[&](auto&& self,int h,int p,int i,int visited)->void{
        if(i<0||p<0||p>2)return;
        visited|=!h;
        if(!seen.insert({h,p,i,visited}).second)return;
        if(visited){
            int d=2*h-1-4*p;
            if(!h)best[i+W]=max(best[i+W],d+4);
            if(!h&&p)d+=6;
            best[i]=max(best[i],d);
        }
        auto append=[&](char c){return code(words[i]+c);};
        if(!h){
            if(p==2)self(self,1,0,i,visited);
            self(self,1,p,append('U'),visited);
        }else{
            if(p==1)self(self,0,1,i,visited);
            self(self,0,p,append('D'),visited);
            self(self,0,p-1,append('R'),visited);
            self(self,0,p+1,append('S'),visited);
        }
    };
    visit(visit,0,2,0,0);
    visit(visit,1,1,0,0);
    return best;
}

int root(const Kids& g){
    int n=g.size();
    check(1<=n&&n<=4);
    if(n<=3)return go(A,g,Root,true).gain();
    int best=none;
    for(int mask=1;mask<(1<<n);mask++){
        Kids p,t;
        for(int i=0;i<n;i++)(mask>>i&1?p:t).push_back(g[i]);
        if(p.size()>3)continue;
        int d=loop(p);
        if(d!=none)best=max(best,d+go(A,t,Root,true).gain());
    }
    return best;
}
void verify(){
    int o=pair_id(true);
    auto special=opening_with_mate();
    auto extra=extras(P[B]);
    for(int q:{J,L,Y}){
        auto mates=q==J?Kids{-1}:P[q];
        int n=0,rerooted=0,low=100,final_low=100;
        for(int m:mates)for(auto& t:extra){
            auto g=first(o,t);
            if(m>=0)g.push_back(m);
            int z=root(g);
            ++n;
            low=min(low,z);
            if(z<0){
                check(t.empty()&&m>=0);
                ++rerooted;
                for(int i=0;i<D;i++)for(int j=0;j<D;j++){
                    int d=T[m].cells[i*D+j];
                    if(special[i]!=none&&special[j]!=none&&d!=none)
                        z=max(z,special[i]+special[j]+d);
                }
            }
            final_low=min(final_low,z);
            check(z>=0);
        }
        cout<<"mate "<<(q==J?"none":name(q))<<" cases "<<n<<" min "<<low
            <<" rerooted "<<rerooted<<" final "<<final_low<<endl;
    }
}
void dump(){
    auto a=terminal(false),b=terminal(true),c=opening_with_mate();
    for(int i=0;i<D;i++)
        cout<<i<<" "<<a[i]<<" "<<b[i]<<" "<<c[i]<<"\n";
}

}

int main(int argc,char** argv){
    if(argc==2&&string(argv[1])=="--triangle"){
        simplicial_pairs::dump();
        return 0;
    }
    check(argc==1);
    simplicial_pairs::branches();
    simplicial_pairs::verify();
}
