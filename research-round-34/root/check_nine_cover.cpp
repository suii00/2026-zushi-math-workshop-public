// NineCover.md. Single-game synchronization from check_general.cpp,
// followed by a two-coordinate table for the reduced trees.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required to check the closed families."
#endif

namespace {
using namespace std;
const array<string,20> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC",
    "UD", "UL", "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC", "DUC","DDD","DLL","DLD"
};
constexpr int W=20;

// Insert a two-letter identity just before or after a visible letter,
// or at the packed start. Interior jumps between letters are unchanged.
set<string> expand(string w, size_t limit) {
    set<string> all;
    vector<string> todo{w};
    while (!todo.empty()) {
        string a = todo.back();
        todo.pop_back();
        if (!all.insert(a).second || a.size()+2 > limit) continue;
        for (size_t i = 0; i <= a.size(); ++i) {
            auto insert_loop = [&](bool full) {
                todo.push_back(a.substr(0,i)+(full ? "DC" : "CD")+a.substr(i));
            };
            insert_loop(i == 0 || a[i-1] == 'C');
            if (i < a.size()) insert_loop(a[i] != 'C');
        }
    }
    return all;
}

using Triple = array<int,3>; // output, A, B
vector<Triple> single_rules;

// Attach B's root as a child to A's root.  Each operation of B must
// be synchronized, while A may also address the new exterior.
void join(const string &a, const string &b, string c, int i, int j,
          set<Triple> &rules) {
    if (a.size() < b.size() || c.size()+a.size()-b.size() > 4) return;
    if (b.empty()) {
        c += a;
        auto it = find(words.begin(), words.end(), c);
        if (it != words.end())
            rules.insert({static_cast<int>(it-words.begin()), i, j});
        return;
    }
    join(a.substr(1),b,c+a[0],i,j,rules);
    const string pair = a.substr(0,1)+b[0];
    if (pair == "DD") c += 'U';
    else if (pair == "DC") c += 'L';
    else if (pair != "CU" && pair != "DL" && pair != "LD" && pair != "UC") return;
    join(a.substr(1),b.substr(1),c,i,j,rules);
}

void build_rules() {
    vector<set<string>> left(W), right(W);
    for (int i = 0; i < W; ++i) {
        left[i] = expand(words[i],10);
        right[i] = expand(words[i],6);
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j)
        for (auto &a : left[i]) for (auto &b : right[j])
            join(a,b,"",i,j,rules);

    single_rules.assign(rules.begin(),rules.end());
}

enum {B,WP,S,T,L,H,NC}; // black, white pending, black, white closed, singleton R, larger R
const int maxT=4,maxR=11;
// Entry i stores the largest certified R count with at least i white pegs.
struct V{
  array<signed char,5> a{-1,-1,-1,-1,-1};
  void set(int t,int r) {
    assert(t>=0 && r>=0);
    for(int j=min(4,t); j>=0&&a[j]<r; --j) a[j]=min(6,r);
  }
  void mix(const V &x,const V &y) {
    for(int i=0;i<5&&x.a[i]>=0;++i)for(int j=0;j<5&&y.a[j]>=0;++j)
      set(i+j,x.a[i]+y.a[j]);
  }
  bool below(const V &x)const {
    for (int i=0;i<5;++i) if(a[i]>x.a[i])return false;
    return true;
  }
  int best() const{
    int b=-1;
    for(int i=0;i<5&&a[i]>=0;++i)b=max(b,i+(a[i]>=1)+(a[i]>=6));
    return b;
  }
};
struct Row{
  // Mode 1 requires an empty root (unfinished pair) or a hole in this R block.
  V v[2][20];
  bool below(const Row&x)const{
    for(int i:{0,1})for(int j=0;j<20;++j)if(!v[i][j].below(x.v[i][j]))return false;
    return true;
  }
};
vector<Row> bucket[NC][maxT+1][maxR+1];
long long total=0, roots[2][3]={};
int least[2]={99,99};
void put(int c,int t,int r,const Row& z){
  assert(0<=c && c<NC && 0<=t && t<=maxT && 0<=r && r<=maxR);
  ++total;
  if((c==S||c==T||c==H)&&((t==4&&r==8)||(t==3&&r==11))){
    int v=c==H;
    int gain=max({z.v[v][1].best(),z.v[v][7].best(),z.v[v][2].best()+1});
    assert(gain>=4);
    least[4-t]=min(least[4-t],gain);
    ++roots[4-t][c==S ? 0 : c==T ? 1 : 2];
  }
  auto &a=bucket[c][t][r];
  for(auto&x:a)if(x.below(z))return;
  erase_if(a,[&](const auto&x){return z.below(x);});
  a.push_back(z);
}
void run(){
  build_rules();
  assert(single_rules.size()==370);
  assert(words[1]=="D" && words[7]=="UC" && words[2]=="U" && words[3]=="DC");
#ifdef REVERSE_RULES
  reverse(single_rules.begin(),single_rules.end());
#endif
  for(int c :{B,WP,L}) {
    Row a;
    a.v[0][0].set(c==WP,c==L);
    a.v[0][3]=a.v[0][0];
    a.v[0][1].set(0,0);
    a.v[1][1].set(0,0);
    put(c,0,c==L,a);
  }
  for(int n=2;n<=17;++n){
    for(int c=0;c<NC;++c)for(int t=0;t<=4;++t){
      int r=n-2*t-(c==B||c==WP);
      if(r<0||r>maxR||(r>8&&t==4))continue;
      auto join_all=[&](int p,int q,int kind){
        // 1 close pair from a bare parent, 2 within R, 0 attach completed child
        int u=t-(kind==1);
        for(int i=0;i<=u;++i)for(int j=0;j<=r;++j){
          if(kind==1&&(i||j))continue;
          if(bucket[p][i][j].empty() || bucket[q][u-i][r-j].empty()) continue;
          assert(2*i+j+(p==B||p==WP)<n);
          assert(2*(u-i)+r-j+(q==B||q==WP)<n);
          for(auto &a:bucket[p][i][j])for(auto &b:bucket[q][u-i][r-j]){
            Row z;
            for(auto [d,x,y]:single_rules){
              if(kind==1){
                z.v[0][d].mix(a.v[0][x],b.v[1][y]);
                z.v[0][d].mix(a.v[1][x],b.v[0][y]);
              } else if(kind==2){
                z.v[0][d].mix(a.v[0][x],b.v[0][y]);
                z.v[1][d].mix(a.v[0][x],b.v[1][y]);
                z.v[1][d].mix(a.v[1][x],b.v[0][y]);
              } else {
                for(int h=0;h<2;++h)z.v[h][d].mix(a.v[h][x],b.v[q==H][y]);
              }
            }
            put(c,t,r,z);
          }
        }
      };
      if(c==S)join_all(B,WP,1);
      if(c==T)join_all(WP,B,1);
      if(c==H)for(int p:{L,H})for(int q:{L,H})join_all(p,q,2);
      join_all(c,S,0);
      if(c==B||c==S)for(int q:{T,H})join_all(c,q,0);
    }
  }
  cout<<"rules "<<single_rules.size()<<", productions "<<total<<"\n";
  for(int h : {0,1}) {
    cout<<"pairs "<<4-h<<", rest "<<8+3*h<<", roots S T H";
    for (auto p:roots[h]) {assert(p>0);cout<<" "<<p;}
    cout<<", min "<<least[h]<<"\n";
  }
}
}
int main(){run();}
