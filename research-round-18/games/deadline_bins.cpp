// Check certificate windows chosen when the prefix changes its least missing value.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

int main(){
    const int N=2000000, limit=3*N;
    vector<int> a(limit),rank(limit),last(limit,-1),freq(limit);
    for(int i=0;i<limit;++i){
        int x=a[i]; rank[i]=freq[x]++;
        if(i+1<limit) a[i+1]= last[x]<0 ? 0 : i-last[x];
        last[x]=i;
    }
    vector<char> present(limit);
    vector<pair<int,int>> records;
    int d=0;
    for(int n=1;n<=N;++n){
        present[a[n-1]]=true;
        while(present[d])++d;
        if(n>=100 && (records.empty() || records.back().second!=d)) records.emplace_back(n,d);
    }
    for(int blocks:{1,2,4,8,16,32}){
        map<int,int> needs;
        vector<int> fail;
        for(auto [n,gap]:records){
            bool pass=false;
            for(int q:{1,2,4,8,16,32,64,128,256,512,1024,2048,4096}){
                vector<int> weight(blocks*q);
                for(int t=max(n-1,gap);t<3*n-1;++t) if(a[t]==a[t-gap]){
                    int interior=rank[t]-rank[t-gap]-1;
                    int b=(long long)(t-n+1)*blocks/(2*n);
                    weight[b*q+a[t]%q]+=1-interior;
                }
                if(*max_element(weight.begin(),weight.end())>0){
                    ++needs[q];pass=true;break;
                }
            }
            if(!pass) fail.push_back(gap);
            if(blocks==1 && gap==379){
                    map<int,int> by_letter;
                    for(int t=max(n-1,gap);t<3*n-1;++t) if(a[t]==a[t-gap])
                        by_letter[a[t]]+=2-rank[t]+rank[t-gap];
                    int best=by_letter.begin()->second;
                    for(auto [letter,w]:by_letter) best=max(best,w);
                    cout<<"unstratified exact letter test: prefix "<<n<<" d "<<gap
                        <<" best cell "<<best<<" observed letters "<<by_letter.size()<<"\n";
            }
        }
        cout<<"B "<<blocks<<" least successful q: ";
        for(auto [q,count]:needs) cout<<q<<'='<<count<<' ';
        cout<<"unresolved d:"; for(int gap:fail) cout<<' '<<gap;
        cout<<" / "<<records.size()<<" prefix intervals\n";
    }
}
