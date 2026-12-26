// Interior of an arc and the two small blocks. Include after CactusEntry.
#pragma once

namespace {
// State: the two input word positions, output position, and a single
// bare vertex s. For a hub s is the center; for the square the first
// input is the center and s is one of the two output vertices.
struct OneVertex {
    bool square;
    vector<array<int,4>> rules;
    vector<array<int,6>> doubles;
    int tab[S][S][S];

    explicit OneVertex(bool square_case):square(square_case) {
        for (auto &a:tab) for (auto &b:a) for (auto &c:b) c=missing;
        for (int i=0;i<W;++i) for (int j=0;j<W;++j)
            for (const auto &a:expand(words[i],6)) for (const auto &b:expand(words[j],6))
                for (int k=0;k<W;++k) record(i,j,a,b,k);
        for (int k=0;k<S;++k) for (int i=0;i<S;++i) for (int j=0;j<S;++j)
            if (tab[k][i][j]!=missing) rules.push_back({k,i,j,tab[k][i][j]});

        // Pair two valid schedules for a saved sum or twice a single slot.
        map<pair<int,int>,int> ids;
        for (int k=S;k<N;++k) ids[slots[k-S]]=k;
        auto encode=[&](int i,int j)->pair<int,int> {
            if (ids.contains(minmax(i,j))) return {ids[minmax(i,j)],-1};
            return minmax(i,j);
        };
        map<array<int,5>,int> sums;
        for (int k=0;k<N;++k) {
            auto [l,r]=k<S?pair{k,k}:slots[k-S];
            for (auto [x,a,b,rx]:rules) if (x==l)
                for (auto [y,c,d,ry]:rules) if (y==r) {
                    auto [i,j]=encode(a,c);
                    auto [m,n]=encode(b,d);
                    if (j<0 || n<0) {
                        array<int,5> tag{k,i,j,m,n};
                        if (!sums.contains(tag) || sums[tag]<rx+ry) sums[tag]=rx+ry;
                    }
                }
        }
        for (auto [tag,s]:sums) doubles.push_back({tag[0],tag[1],tag[2],tag[3],tag[4],s});
    }

    void record(int i,int j,const string &a,const string &b,int k) {
        bool seen[7][7][5][2]={};
        vector<array<int,4>> todo{{0,0,0,1}};
        while (!todo.empty()) {
            auto [p,q,r,s]=todo.back();
            todo.pop_back();
            if (seen[p][q][r][s]) continue;
            seen[p][q][r][s]=true;
            char x=a[p],y=b[q],z=words[k][r];
            if (!x && !y && !z) {
                for (int e=0;e<=!s;++e) for (int l=s;l<=1;++l) for (int h=0;h<=1;++h) {
                    if (square ? ((!l && !h)||(e && !h)) : h<s) continue;
                    auto &t=tab[2*k+e][2*i+l][2*j+h];
                    t=max(t,5*s);
                }
            }
            // In both cases s is on the output boundary and touches X.
            if ((x=='L'&&s)||(x=='U'&&!s)) todo.push_back({p+1,q,r,s^1});
            if ((z=='D'&&s)||(z=='C'&&!s)) todo.push_back({p,q,r+1,s^1});
            if (s&&((z=='U'&&x=='D')||(z=='L'&&x=='C'))) todo.push_back({p+1,q,r+1,0});
            if (square) {
                // The path is s-X-Y and both s and Y are on the boundary.
                if ((x=='L'&&y=='D')||(x=='D'&&y=='L')||
                    (x=='U'&&y=='C')||(x=='C'&&y=='U')) todo.push_back({p+1,q+1,r,s});
                if (x=='D'&&((s&&y=='C')||(!s&&y=='D'))) todo.push_back({p+1,q+1,r,s^1});
                if (z && y==z) todo.push_back({p,q+1,r+1,s});
                if (y=='D'&&((z=='U'&&x=='D')||(z=='L'&&x=='C'))) todo.push_back({p+1,q+1,r+1,s});
            } else {
                // The path is X-s-Y and only s is on the boundary.
                if ((y=='L'&&s)||(y=='U'&&!s)) todo.push_back({p,q+1,r,s^1});
                if (s&&((x=='D'&&y=='C')||(x=='C'&&y=='D'))) todo.push_back({p+1,q+1,r,0});
                if (s&&((z=='U'&&y=='D')||(z=='L'&&y=='C'))) todo.push_back({p,q+1,r+1,0});
            }
        }
    }

    Profile use(const Profile &p,const Profile &q) const {
        Profile t;
        t.t=square ? 1+q.t>p.t : (1-p.t)*(1-q.t);
        int shift=square ? 1+5*(p.t-1) : 1-5*t.t;
        for (auto [k,i,j,b]:rules) if (p.v[i]!=missing && q.v[j]!=missing)
            t.v[k]=max(t.v[k],p.v[i]+q.v[j]+shift+b);
        for (auto [k,i,j,l,m,b]:doubles) {
            int x=p.total(i,j),y=q.total(l,m);
            if (x==missing || y==missing) continue;
            int s=x+y+2*shift+b;
            if (k<S) s=(s+(s>0))/2;
            t.v[k]=max(t.v[k],s);
        }
        t.normalize();
        return t;
    }
};

// As in check_cactus_dense.cpp, with coefficient 5 and no cycle penalty.
vector<Triple> tri_s;
vector<Double> tri_d;

// Join the roots by one edge and use BOTH as the output boundary.
void together(const string &a, const string &b, string c, int i, int j,
              set<Triple> &rules) {
    if (c.size()+max(a.size(),b.size())-min(a.size(),b.size()) > 4) return;
    if (b.empty() || a.empty()) {
        c += a+b;
        auto it = find(words.begin(), words.end(), c);
        if (it != words.end())
            rules.insert({static_cast<int>(it-words.begin()), i, j});
        return;
    }
    together(a.substr(1),b,c+a[0],i,j,rules);
    together(a,b.substr(1),c+b[0],i,j,rules);
    const string pair = a.substr(0,1)+b[0];
    if (pair == "DD") c += 'U';
    else if (pair == "DC" || pair == "CD") c += 'L';
    else if (pair != "CU" && pair != "DL" && pair != "LD" && pair != "UC") return;
    together(a.substr(1),b.substr(1),c,i,j,rules);
}

void pair_rules() {
    array<set<string>,W> expanded;
    for (int i = 0; i < W; ++i) {
        expanded[i] = expand(words[i],6);
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j)
        for (auto &a : expanded[i]) for (auto &b : expanded[j])
            together(a,b,"",i,j,rules);

    array<vector<pair<int,int>>,S> inputs;
    for (auto [k,i,j] : rules) {
        inputs[2*k].push_back({2*i+1,2*j});
        inputs[2*k].push_back({2*i,2*j+1});
        inputs[2*k+1].push_back({2*i+1,2*j+1});
    }
    for (int k = 0; k < S; ++k) for (auto [i,j] : inputs[k])
        tri_s.push_back({k,i,j});
    map<pair<int,int>,int> ids;
    for (int k = S; k < N; ++k) {
        ids.emplace(slots[k-S],k);
    }
    auto encode = [&](int x, int y) -> pair<int,int> {
        auto it = ids.find(minmax(x,y));
        if (it != ids.end()) return {it->second,-1};
        return minmax(x,y);
    };
    set<Double> pairs;
    for (int k = 0; k < N; ++k) {
        auto [i,j] = k < S ? pair{k,k} : slots[k-S];
        for (auto [x1,y1] : inputs[i]) for (auto [x2,y2] : inputs[j]) {
            auto [a,b] = encode(x1,x2);
            auto [c,d] = encode(y1,y2);
            if (b < 0 || d < 0) pairs.insert({k,a,b,c,d});
        }
    }
    tri_d.assign(pairs.begin(), pairs.end());
}

Profile both(const Profile &x, const Profile &y) {
    Profile z;
    z.t = max(x.t,y.t);
    int bonus = 5*x.t*y.t;
    for (auto [k,i,j] : tri_s) {
        if (x.v[i] == missing || y.v[j] == missing) continue;
        z.v[k] = max(z.v[k], x.v[i]+y.v[j]+bonus);
    }
    for (auto [k,a,b,c,d] : tri_d) {
        int left = x.total(a,b), right = y.total(c,d);
        if (left == missing || right == missing) continue;
        int bound = left+right+2*bonus;
        if (k < S) bound = (bound+(bound>0))/2;  // ceil, also for negatives
        z.v[k] = max(z.v[k],bound);
    }
    z.normalize();
    return z;
}

// For X-Q-Y, interleave two exterior words at X,Y. Record the required
// middle word (on Q) and the delivered word on the output boundary X,Y.
struct Corners {
    set<array<int,4>> table;
    map<string,int> out;
    map<string,vector<int>> middle;
    set<string> op,mp;

    Corners() {
        for (int i=0;i<W;++i) {
            out[words[i]]=i;
            for (const auto &s:expand(words[i],8)) middle[s].push_back(i);
        }
        for (const auto &[s,id]:out) for (size_t k=0;k<=s.size();++k) op.insert(s.substr(0,k));
        for (const auto &[s,id]:middle) for (size_t k=0;k<=s.size();++k) mp.insert(s.substr(0,k));
        for (int i=0;i<W;++i) for (int j=0;j<W;++j) rec(words[i],words[j],"","",i,j);
    }

    void rec(const string &x,const string &y,string c,string w,int i,int j) {
        if (!op.contains(w) || !mp.contains(c)) return;
        if (x.empty() && y.empty()) {
            if (!out.contains(w) || !middle.contains(c)) return;
            int k=out[w];
            for (int q:middle[c]) {
                table.insert({2*k,2*i+1,2*j+1,2*q});
                table.insert({2*k,2*i,2*j,2*q+1});
                table.insert({2*k+1,2*i+1,2*j+1,2*q});
            }
            return;
        }
        for (int mode:{0,1}) {
            const auto &a=mode?y:x;
            if (a.empty()) continue;
            auto step=[&](string z,string s) { rec(mode?x:x.substr(1),mode?y.substr(1):y,z,s,i,j); };
            step(c,w+a[0]);
            if (a[0]=='D') {
                step(c+'D',w+'U');
                step(c+'C',w+'L');
                step(c+'L',w);
            }
            if (a[0]=='C') step(c+'U',w);
            if (a[0]=='U') step(c+'C',w);
            if (a[0]=='L') step(c+'D',w);
        }
        if ((x[0]=='D'&&y[0]=='C')||(x[0]=='C'&&y[0]=='D'))
            rec(x.substr(1),y.substr(1),c+'D',w,i,j);
    }

    Profile use(const Profile &x,const Profile &y,const Profile &q) const {
        Profile p;
        p.t=x.t+y.t>q.t;
        int shift=5*min(x.t+y.t,q.t);
        for (auto [k,a,b,c]:table) if (x.v[a]!=missing && y.v[b]!=missing && q.v[c]!=missing)
            p.v[k]=max(p.v[k],x.v[a]+y.v[b]+q.v[c]+shift);
        p.normalize();
        return p;
    }
};
} // namespace
