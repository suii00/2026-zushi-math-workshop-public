#define CHECK_ADJACENT_GAPS
#include "check_one_gap.cpp"
// Reconstruct local schedules by enumerating all jumps. Zero is the only
// site whose occupation is recorded. Each port has its own distal site.
using Node=array<int,5>; // 0 occupation, 1 upper port, 2..4 child ports
int main() {
    long long total=0, cases=0;
    for(int k=0;k<=3;k++)for(auto mode:{Branch,Root,Loop}){
        int first=mode==Branch?1:2,last=k+1;
        vector<pair<int,int>> edges;
        for(int i=first;i<=last;i++){
            edges.emplace_back(0,i);
            edges.emplace_back(i,i+4);
        }
        auto edge=[&](int a,int b) {
            return find(edges.begin(),edges.end(),make_pair(min(a,b),max(a,b)))!=edges.end();
        };
        vector<array<int,3>> jumps;
        for(int a=0;a<=8;a++)for(int b=0;b<=8;b++)for(int c=0;c<=8;c++)
            if(a!=c&&edge(a,b)&&edge(b,c)&&!min({a,b,c}))jumps.push_back({a,b,c});
        set<Node> done;
        vector<Node> todo{Node{mode==Branch,0,0,0,0}};
        while(!todo.empty()){
            auto x=todo.back();todo.pop_back();
            if(!done.insert(x).second)continue;
            for(auto abc:jumps){
                if(x[0]!=(abc[2]!=0))continue;
                Node z=x;z[0]=!x[0];
                bool good=true;
                for(int t:{0,1}){
                    int a=abc[t],b=abc[t+1];
                    if(a&&b)continue;
                    int i=a+b;
                    bool out=(i==1)==(a==0);
                    char letter=(out?"SU":"DR")[t];
                    z[i]=code(words[x[i]]+letter);
                    if(z[i]<0)good=false;
                }
                if(good)todo.push_back(z);
            }
        }
        for(int q:{0,1}){
            set<Record> allowed;
            for(auto x:done){
                if(k==3&&x[4]==0)continue;
                if(mode==Branch&&k&&x[1]==0)continue;
                if(mode==Loop&&x[0])continue;
                for(int i=0;i<=last;i++){
                    if(i>0&&(i<first||mode==Loop||q!=x[0]))continue;
                    Node z=x;if(i)z[i]+=W;
                    allowed.insert(Record{z[1],x[0]*(q?-2:1)+2*(i>1),{z[2],z[3],z[4]}});
                }
            }
            auto &known=scripts(k,mode)[q];
            check(known==vector<Record>(allowed.begin(),allowed.end()));
            cases++;total+=known.size();
        }
    }
    check(cases==24 && total==36934);
    cout<<"independent local projections "<<cases<<" records "<<total<<" verified\n";
}
