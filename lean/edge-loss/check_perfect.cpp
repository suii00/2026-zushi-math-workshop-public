// C++20. Reuse the local word enumeration and induction of Half.md.
#define PERFECT_ROOTS
#include "check_half.cpp"

int main(){
    verify_words();
    for(int round=1;;round++){
        fill_n(triples,5,0);
        size_t last=T.size();
        process(O,collect({E}));
        process(E,collect({E}),-1,0,O);
        if(last==T.size()){
            cout<<"rounds "<<round<<" tables "<<T.size()
                <<" E "<<P[E].size()<<" O "<<P[O].size()
                <<" triples "<<triples[E]<<' '<<triples[O]<<endl;
            break;
        }
    }
    check(!P[E].empty()&&!P[O].empty());

    // At h, first process a set of children returning to the hole,
    // then finish with another set where h can be matched or occupied.
    map<vector<int>,int> endings;
    int total[6]{},negative[6]{},low[6]={};
    auto verify=[&](const vector<int>& x){
        int n=x.size();
        ++total[n];
        int best=none;
        for(int mask=0;mask<(1<<n)-1;mask++){
            vector<int> a,b;
            for(int i=0;i<n;i++)(mask>>i&1?a:b).push_back(x[i]);
            if(a.size()>3||b.size()>3)continue;
            int gain=a.empty()?0:loop(a);
            if(gain==none)continue;
            if(!endings.count(b))endings[b]=go(E,b,Hole).gain();
            int g=endings.at(b);
            if(g!=none)best=max(best,gain+g);
            if(best>=0)break;
        }
        // A nonleaf always uses a nonempty upper word in both plays.
        // A single finite entry with empty words forces a leaf.
        bool leaf=false;
        for(int i:{0,W})for(int j:{0,W})
            leaf|=T[x.front()].cells[i*D+j]!=none;
        if(best<0)++negative[n];
        low[n]=min(low[n],best);
        check(best>=-2);
        if(n>=3||(n==2&&!leaf))check(best>=0);
    };

    // Keep at least two E children when there were at least two.
    // With three remaining, no single one can close. With four,
    // neither a single one nor any pair can close.
    for(int a:P[O]){
        verify({a});
        for(int i:P[E]){
            verify({a,i});
            for(int j:P[E])if(j>=i){
                verify({a,i,j});
                if(loop({i})>=0||loop({j})>=0)continue;
                for(int k:P[E])if(k>=j&&loop({k})<0){
                    verify({a,i,j,k});
                    if(loop({i,j})>=0||loop({i,k})>=0||loop({j,k})>=0)continue;
                    for(int l:P[E])if(l>=k&&loop({l})<0&&loop({i,l})<0&&
                                      loop({j,l})<0&&loop({k,l})<0)verify({a,i,j,k,l});
                }
            }
        }
    }
    for(int i=1;i<=5;i++)
        cout<<"degree "<<i<<" inputs "<<total[i]<<" negative "<<negative[i]
            <<" lower bound "<<low[i]<<endl;
}
