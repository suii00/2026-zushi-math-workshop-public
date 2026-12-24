#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

// Exhaust all words whose designated letter 2 is 1-balanced.
// For each length h, lo[h],hi[h] are extremal counts over all factors.
using namespace std;
struct Search {
    int limit;
    vector<int> lo,hi;
    vector<array<int,3>> pref;
    vector<long long> layers;
    vector<string> first;
    string word;
    explicit Search(int n):limit(n),lo(n+1,n+1),hi(n+1,-1),pref(n+1),layers(n+1),first(n+1){}
    void visit(int n) {
        ++layers[n];
        if (first[n].empty()) first[n]=word;
        if(n==limit)return;
        for(int a=0;a<3;++a){
            const int m=n+1;
            pref[m]=pref[n];
            ++pref[m][a];
            bool bad=false;
            for(int h=2;2*h<=m&&!bad;++h){
                bool equal=true;
                for(int c=0;c<2;++c)
                    equal=equal && pref[m][c]+pref[m-2*h][c]==2*pref[m-h][c];
                bad=equal;
            }
            if(bad)continue;
            vector<pair<int,int>> old;
            for(int h=1;h<=m;++h){
                int cnt=pref[m][2]-pref[m-h][2];
                if(max(hi[h],cnt)-min(lo[h],cnt)>1){bad=true;break;}
                old.emplace_back(lo[h],hi[h]);
                lo[h]=min(lo[h],cnt);hi[h]=max(hi[h],cnt);
            }
            if(!bad){word.push_back(char('0'+a));visit(m);word.pop_back();}
            for(int j=0;j<(int)old.size();++j){lo[j+1]=old[j].first;hi[j+1]=old[j].second;}
        }
    }
};
int main(int argc,char**argv){
    Search s(argc>1?stoi(argv[1]):90);
    s.visit(0);
    for(int i=1;i<=s.limit;++i){
        cout<<i<<" "<<s.layers[i]<<" "<<s.first[i]<<"\n";
        if(!s.layers[i])break;
    }
}
