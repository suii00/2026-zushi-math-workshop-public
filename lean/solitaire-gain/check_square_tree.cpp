// Compare D then U with U then D on arbitrary configurations of a rooted tree.
// Input is a list of canonical parenthesis codes with one root per line.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using Word = uint64_t;
using Mask = unsigned;
struct Move {Mask take, put;};
struct Table {
    int width;
    vector<Word> data;
    explicit Table(int size): width((size+63)/64),data(width*size) {}
    Word* operator[](Mask p){return data.data()+p*width;}
    void add(Mask p,Word* src){
        Word *dst=(*this)[p];
        for(int i=0;i<width;++i)dst[i]|=src[i];
    }
    void put(Mask p,Mask bit){(*this)[p][bit/64]|=Word(1)<<(bit%64);}
};
struct Totals {
    long long trees=0,pairs=0,miss=0;
    int n=0;
    void show(){
        if(n)cout<<"size "<<n<<" trees "<<trees<<" pairs "<<pairs<<" late "<<miss<<endl;
    }
};
void verify(const string& code,Totals& stats){
    const int n=code.size()/2;
    assert(n>0&&n<=13&&code.size()==unsigned(n)*2);
    vector<int> stack;
    vector<vector<int>> adj(n);
    int id=0;
    for(char c:code){
        if(c=='('){
            assert(id<n);
            if(id){
                assert(!stack.empty());
                int p=stack.back();
                adj[p].push_back(id);
                adj[id].push_back(p);
            }
            stack.push_back(id++);
        }else{
            assert(c==')'&&!stack.empty());
            stack.pop_back();
        }
    }
    assert(id==n&&stack.empty());
    if(stats.n!=n){stats.show(); stats=Totals{};stats.n=n;}
    ++stats.trees;
    vector<Move> jumps;
    for(int i=0;i<n;i++)for(int a:adj[i])for(int b:adj[i])if(a!=b)
        jumps.push_back({(1u<<i)|(1u<<a),1u<<b});
    const Mask limit=1u<<n;
    Table normal(limit),lastD(limit),afterU(limit),DU(limit),UD(limit);
    // Rows encode all possible targets. After an internal jump the number
    // of pegs decreases, so process states in order of increasing weight.
    vector<Mask> order;
    for(int k=0;k<=n;k++)for(Mask m=0;m<limit;++m)if(popcount(m)==k)order.push_back(m);
    for(Mask m:order){
        normal.put(m,m);
        if(m&1){
            lastD.add(m,normal[m^1]);
            DU.add(m,afterU[m^1]);
            for(int j:adj[0])if(m&(1u<<j)){
                Mask q=m^1^(1u<<j);
                afterU.add(m,normal[q]);
                UD.add(m,lastD[q]);
            }
        }
        for(auto [a,b]:jumps)if((m&(a|b))==a){
            Mask q=m^a^b;
            for(Table* t:{&normal,&lastD,&afterU,&DU,&UD})t->add(m,(*t)[q]);
        }
    }
    for(Mask m=0;m<limit;++m)for(int i=0;i<DU.width;++i){
        stats.pairs+=popcount(DU[m][i]);
        if(Word bad=DU[m][i]&~UD[m][i]){
            cout<<"failure "<<code<<" "<<m<<" "<<(64*i+countr_zero(bad))<<endl;
            assert(!bad);
        }
        // Stronger test: D first and U last in the original, D last in the replacement.
        if(m&1){
            Word ends=0;
            // Restrict U to the last operation by reading the ordinary closure below.
            for(int j:adj[0]){
                Mask b=1u<<j;
                if(i*64u&b)continue;
                if(j<6){
                    constexpr Word zeros[]={0,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,
                        0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};
                    ends|=(normal[m^1][i]>>(b+1))&zeros[j];
                }else ends|=normal[m^1][i+(b/64)]>>1;
            }
            ends&=0x5555555555555555ULL;
            stats.miss+=popcount(ends&~(afterU[m][i]>>1));
        }
    }
}
int main(){
    string code; Totals stats;
    while(cin>>code)verify(code,stats);
    stats.show();
    assert(cin.eof()&&stats.n>0);
}
