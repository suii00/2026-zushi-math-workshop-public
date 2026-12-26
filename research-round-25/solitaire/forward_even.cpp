// Reconstruct the nineteen-vertex board, then solve all single-edge
// deletions by forward dynamic programming, counting bridges separately.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
constexpr int n=19, full=(1<<n)-1;
struct Step { int two,three; };
int main(){
    vector<pair<int,int>> edges{{0,1},{1,2},{2,3},{3,4},{2,5},{5,6},{6,7},{7,8},{7,9}};
    for(int i=12;i<n;i++){
        edges.emplace_back(10,i);edges.emplace_back(11,i);
        if(i<=14)edges.emplace_back(8,i);
        if(i>=16)edges.emplace_back(9,i);
        for(int j=i+1;j<n;j++)edges.emplace_back(i,j);
    }
    vector<int> f(1<<n);
    int orig=0,losses=0,bridges=0,kept=0,larger=0;
    for(int removed=-1;removed<int(edges.size());removed++){
        array<int,n> g{};
        for(int i=0;i<int(edges.size());i++)if(i!=removed){
            auto [x,y]=edges[i];g[x]|=1<<y;g[y]|=1<<x;
        }
        int comp=1,old=0;
        do{
            old=comp;for(int j=0;j<n;j++)if(old>>j&1)comp|=g[j];
        }while(comp!=old);
        if(comp!=full){++bridges;continue;}
        vector<Step> jumps;
        for(int j=0;j<n;j++)for(int i=0;i<n;i++)if(g[j]>>i&1)
            for(int k=0;k<n;k++)if(i!=k&&(g[j]>>k&1)){
                int two=(1<<i)+(1<<j);
                jumps.push_back({two,two+(1<<k)});
            }
        fill(f.begin(),f.end(),-1);
        auto solve=[&](auto&& self,int m)->int{
            int& ans=f[m];if(ans>=0)return ans;
            for(auto a:jumps)if((m&a.three)==a.two)ans=max(ans,self(self,m^a.three));
            if(ans<0)ans=int(popcount(unsigned(m)));
            return ans;
        };
        int best=0;
        for(int i=0;i<n;i++)best=max(best,solve(solve,full-(1<<i)));
        if(removed<0){orig=best;cout<<"original "<<orig<<endl;}
        else if(best<orig){
            auto [i,j]=edges[removed];cout<<"loss "<<i<<" "<<j<<" after "<<best<<endl;
            if(i!=7||(j!=8&&j!=9)||best!=7)return 1;
            ++losses;
        }else if(best==orig)++kept;
        else ++larger;
    }
    cout<<"losses "<<losses<<" equal "<<kept<<" larger "<<larger<<" bridges "<<bridges<<endl;
    return !(orig==8&&losses==2&&bridges==7&&kept==41&&larger==0);
}
