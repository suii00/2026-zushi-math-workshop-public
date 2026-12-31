"""ElevenCover.md. Verify both small trees after removing excess white leaves."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


ODD = r"""
enum {B,WP,S,T,J,X,Y,Z,NC}; // outside pairs, then J and the three stages of a subdividing point
const int maxT=9,maxR=15;
// Entry i stores the largest certified R count with at least i white pegs.
struct V{
  array<signed char,5> a{-1,-1,-1,-1,-1};
  void set(int t,int r) {
    assert(t>=0 && r>=0);
    for(int j=min(4,t); j>=0&&a[j]<r; --j) a[j]=min(5,r);
  }
  void mix(const V &x,const V &y) {
    for(int i=0;i<5&&x.a[i]>=0;++i)for(int j=0;j<5&&y.a[j]>=0;++j)
      set(i+j,x.a[i]+y.a[j]);
  }
  bool below(const V &x)const {
    for (int i=0;i<5;++i) if(a[i]>x.a[i])return false;
    return true;
  }
  int best(int r) const{
    int b=-1;
    for(int i=0;i<5&&a[i]>=0;++i)b=max(b,i+(a[i]>=1)+(r>=7&&a[i]>=5));
    return b;
  }
};
struct Row{
  // Mode 1 requires an empty root (unfinished pair) or a hole in this R block.
  // Second strategy: white pegs minus a penalty for the exposed black point.
  // Mode 1 requires the root to be empty, independently of the first strategy.
  int score[2][20];
  Row(){for(auto &a:score)for(int &v:a)v=-500;}
  V v[2][20];
  bool below(const Row&x)const{
    for(int i:{0,1})for(int j=0;j<20;++j)if(score[i][j]>x.score[i][j]||!v[i][j].below(x.v[i][j]))return false;
    return true;
  }
};
vector<Row> bucket[NC][maxT+1][maxR+1];
long long total=0, roots[10][4]={};
int least[10]={};
void put(int c,int t,int r,const Row& z){
  assert(0<=c && c<NC && 0<=t && t<=maxT && 0<=r && r<=maxR);
  ++total;
  if((c==S||c==T||c==J||c==Z)&&2*t+r==21&&r>=3){
    int v=(c==J||c==Z);
    int gain=max({z.v[v][1].best(r),z.v[v][7].best(r),z.v[v][2].best(r)+1});
    for(int w:{1,2,7}) {
      int p=c==J?max(z.score[0][w]-1,z.score[1][w]):z.score[0][w];
      gain=max(gain,p+(w==2));
    }
    assert(gain>=5);
    least[t]=min(gain,least[t]);
    ++roots[t][c==S ? 0 : c==T ? 1 : c==J? 2:3];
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
  for(auto& x:least)x=100;
  for(int c :{B,WP,J,X}) {
    Row a;
    a.v[0][0].set(c==WP,c>=J);
    a.v[0][3]=a.v[0][0];
    a.v[0][1].set(0,0);
    a.v[1][1].set(0,0);
    a.score[0][0]=a.score[0][3]=(c==WP||c==X);
    a.score[0][1]=a.score[1][1]=0;
    put(c,0,c>=J,a);
  }
  for(int n=2;n<=21;++n){
    for(int c=0;c<NC;++c)for(int t=0;t<=maxT;++t){
      int r=n-2*t-(c==B||c==WP);
      if(r<0||r>maxR||r+2*t>21)continue;
      auto join_all=[&](int p,int q,int kind){
        // 1 close an outside pair, 2 inside R, 0 attach a closed piece.
        int u=t-(kind==1);
        for(int i=0;i<=u;++i)for(int j=0;j<=r;++j){
          if(kind==1&&(i||j))continue;
          // There is only one R component. Enter it through J or Z.
          if(kind==0 && (c>=J || j>0) && r!=j)continue;
          if(kind==1&&r>0&&r%2==0)continue;
          if(bucket[p][i][j].empty() || bucket[q][u-i][r-j].empty()) continue;
          assert(2*i+j+(p==B||p==WP)<n);
          assert(2*(u-i)+r-j+(q==B||q==WP)<n);
          for(auto &a:bucket[p][i][j])for(auto &b:bucket[q][u-i][r-j]){
            Row z;
            for(auto [d,x,y]:single_rules){
              auto add=[&](int h,int v1,int v2,int delta=0){
                if(a.score[v1][x]<-1||b.score[v2][y]<-1)return;
                z.score[h][d]=max(z.score[h][d],a.score[v1][x]+b.score[v2][y]+delta);
              };
              // X closes its pair with the first J child. The next J
              // child of Y, if present, is exposed, as is an entry J.
              if(kind==1||c==Y) {
                add(0,0,1);add(0,1,0);
              } else for(int h=0;h<2;++h) {
                if(q==J){add(h,h,1);add(h,h,0,-1);}
                else add(h,h,0);
              }
              if(kind==1){
                z.v[0][d].mix(a.v[0][x],b.v[1][y]);
                z.v[0][d].mix(a.v[1][x],b.v[0][y]);
              } else if(kind==2){
                z.v[0][d].mix(a.v[0][x],b.v[0][y]);
                z.v[1][d].mix(a.v[0][x],b.v[1][y]);
                z.v[1][d].mix(a.v[1][x],b.v[0][y]);
              } else {
                for(int h=0;h<2;++h)z.v[h][d].mix(a.v[h][x],b.v[q==J||q==Z][y]);
              }
            }
            put(c,t,r,z);
          }
        }
      };
      if(c==S)join_all(B,WP,1);
      if(c==T)join_all(WP,B,1);
      if(c==Y)join_all(X,J,2);
      if(c==Z)join_all(Y,J,2);
      if(c==J)join_all(J,Y,2);
      if(c!=Y&&c!=Z)join_all(c,S,0);
      if(c==B||c==S) {
        join_all(c,T,0);
        if(r>=3) for(int q:{J,Z})join_all(c,q,0);
      }
    }
  }
  cout<<"odd "<<single_rules.size()<<", productions "<<total<<"\n";
  for(int t=3;t<=9;++t) {
    cout<<"pairs "<<t<<", min "<<least[t]<<", roots S T J Z";
    for(auto p:roots[t]) {assert(p>0);cout<<" "<<p;}
    cout<<"\n";
  }
}
}
int main(){run();}
"""


def even(code):
    # Change only the limits, required sizes and the output indices.
    for old, new, count in (
        ("maxT=4,maxR=11", "maxT=6,maxR=12", 1),
        ("roots[2][3]", "roots[3][3]", 1),
        ("least[2]={99,99}", "least[3]={99,99,99}", 1),
        ("((t==4&&r==8)||(t==3&&r==11))", "(t>=4&&r+2*t==20)", 1),
        ("4-t", "t-4", 3),
        ("n<=17", "n<=20", 1),
        ("t<=4", "t<=6", 1),
        ("||(r>8&&t==4)", "", 1),
        ("h : {0,1}", "h : {0,1,2}", 1),
        ("<<4-h", "<<4+h", 1),
        ("<<8+3*h", "<<12-2*h", 1),
    ):
        assert code.count(old) == count, old
        code = code.replace(old, new)
    return code


if __name__ == "__main__":
    assert __debug__
    previous = Path(__file__).with_name("check_nine_cover.cpp").read_text(encoding="utf-8")
    cut = previous.index("enum {B,WP,")
    first = even(previous)
    second = previous[:cut] + ODD
    with TemporaryDirectory() as tmp:
        for name, text, flags in (
            ("even", first, []),
            ("odd", second, []),
            ("odd_reverse", second,
             ["-DREVERSE_RULES", "-fsanitize=undefined", "-fno-sanitize-recover=all"]),
        ):
            source = Path(tmp) / (name + ".cpp")
            exe = source.with_suffix("")
            source.write_text(text, encoding="utf-8")
            run(["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic",
                 *flags, str(source), "-o", str(exe)], check=True)
            run([str(exe)], check=True)
