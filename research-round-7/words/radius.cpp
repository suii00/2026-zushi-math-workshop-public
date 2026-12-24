// Minimal simultaneous displacement of all four cuts of a projected cube.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Cut{int s,h;};
struct Layer {
    string w;
    vector<int> image, value;
    Layer(string t,int d,int e):w(t),image(t.size()+1),value(t.size()+1){
        for(size_t i=0;i<t.size();++i){
            value[i+1]=value[i]+(t[i]=='0'?d:t[i]=='1'?e:0);
            image[i+1]=image[i]+3+(t[i]=='0');
        }
    }
    bool good(int s,int h)const{
        return value[s]+value[s+2*h]==2*value[s+h]&&value[s+h]+value[s+3*h]==2*value[s+2*h];
    }
};
string expand(const string& t){string u;for(char c:t)u+=(c=='0'?"0012":c=='1'?"112":"022");return u;}
vector<Cut> all9(const Layer& a){
    vector<Cut> out;
    for(int h=4096;h<=4108;++h)for(int s=0;s+3*h<=int(a.w.size());++s)
        if(a.good(s,h))out.push_back({s,h});
    return out;
}
template<class F>bool lifts(const Layer& a,const Layer& b,Cut from,int r,F continuation){
    int z[4];for(int j=0;j<4;++j)z[j]=a.image[from.s+j*from.h];
    for(int h=max(1,(z[3]-z[0]-2*r+2)/3);h<=(z[3]-z[0]+2*r)/3;++h){
        int lo=0,hi=int(b.w.size())-3*h;
        for(int j=0;j<4;++j){lo=max(lo,z[j]-j*h-r);hi=min(hi,z[j]-j*h+r);}
        for(int s=lo;s<=hi;++s)if(b.good(s,h)&&continuation(Cut{s,h}))return true;
    }
    return false;
}
bool chain(const vector<Layer>& layers,const vector<Cut>& parents,int r,vector<Cut>& path){
    auto walk=[&](auto& self,int gen,Cut pos)->bool{
        path.push_back(pos);
        if(gen+1==int(layers.size()))return true;
        if(lifts(layers[gen],layers[gen+1],pos,r,[&](Cut p){return self(self,gen+1,p);}))return true;
        path.pop_back(); return false;
    };
    path.clear();for(auto p:parents)if(walk(walk,0,p))return true;return false;
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    int d=stoi(argv[1]),e=stoi(argv[2]),steps=stoi(argv[3]),cap=stoi(argv[4]);
    if((!d&&!e)||steps<1||steps>4||cap<1)return 2;
    string word="0";for(int k=0;k<9;++k)word=expand(word);
    vector<Layer> layers;for(int j=0;j<=steps;++j){layers.emplace_back(word,d,e);if(j<steps)word=expand(word);}
    auto parents=all9(layers.front());vector<Cut> route;
    int hi=1;while(hi<cap&&!chain(layers,parents,hi,route))hi=min(2*hi,cap);
    if(!chain(layers,parents,hi,route)){cout<<d<<' '<<e<<" steps "<<steps<<" parents "<<parents.size()<<" absent_to "<<cap<<'\n';return 0;}
    int lo=-1;while(lo+1<hi){int mid=(lo+hi)/2;if(chain(layers,parents,mid,route))hi=mid;else lo=mid;}
    if(!chain(layers,parents,hi,route))abort();
    cout<<d<<' '<<e<<" steps "<<steps<<" parents "<<parents.size()<<" min_radius "<<hi;
    for(auto p:route)cout<<' '<<p.s<<' '<<p.h;
    cout<<'\n';
}
