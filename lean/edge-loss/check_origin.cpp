// Use the original terminal costs of ForkThird, without any extra words.
#define CHECK_FORK
#define CHECK_FIXED_HOLE
#include "check_active.cpp"

int main(){
    for(int s=0;s<=5;s++)stage(s);
    for(int q:{A,B}){
        map<int,int> hist;
        for(int i:P[q]){
            int value=6*none;
            for(int k:{1,2,3}){
                int z=direct(A,vector<int>(k,i),Loop).gain();
                value=max(value,(6/k)*z);
            }
            check(value>=0);
            // The omitted case has the upper edge unused in both plays.
            if(value<6)check(q==A&&T[i].cells[0]!=none);
            if(q==B)check(value>=12);
            ++hist[value];
        }
        for(auto [value,count]:hist)cout<<name(q)<<" six times margin "<<value<<" cases "<<count<<endl;
    }
}
