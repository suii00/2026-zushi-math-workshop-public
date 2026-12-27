#pragma once
// Merge two boards by all edges between their boundaries and address
// the union. The first board must have a clique as its boundary.
// See Ptolemaic.md for strict and reserved terminal conditions.
namespace {
struct JointBoundary {
    vector<Triple> single;
    vector<Double> paired;

    // Read a prefix of each word. Each path through this recursion
    // specifies which operations should be synchronized.
    static void emit(const string &a,const string &b,string c,int i,int j,
                     set<Triple> &rules) {
        size_t gap=max(a.size(),b.size())-min(a.size(),b.size());
        if (gap+c.size()>4) return;
        if (a.empty() || b.empty()) {
            auto k=find(words.begin(),words.end(),c+a+b);
            if (k!=words.end()) rules.insert({int(k-words.begin()),i,j});
            return;
        }
        emit(a.substr(1),b,c+a.front(),i,j,rules);
        emit(a,b.substr(1),c+b.front(),i,j,rules);
        auto pair=a.substr(0,1)+b.front();
        if (pair=="DD") c+='U';
        else if (pair=="DC" || pair=="CD") c+='L';
        else if (pair!="CU" && pair!="UC" && pair!="LD" && pair!="DL") return;
        emit(a.substr(1),b.substr(1),c,i,j,rules);
    }

    JointBoundary() {
        array<set<string>,W> expanded;
        for (int i=0;i<W;++i) expanded[i]=expand(words[i],6);
        set<Triple> rules;
        for (int i=0;i<W;++i) for (int j=0;j<W;++j)
            for (const auto &a:expanded[i]) for (const auto &b:expanded[j])
                emit(a,b,"",i,j,rules);

        array<vector<pair<int,int>>,S> use;
        for (auto [k,i,j]:rules) {
            use[2*k].emplace_back(2*i+1,2*j);
            use[2*k].emplace_back(2*i,2*j+1);
            use[2*k+1].emplace_back(2*i+1,2*j+1);
        }
        for (int k=0;k<S;++k)
            for (auto [i,j]:use[k]) single.push_back({k,i,j});
        auto code=[](int a,int b) {
            if (a>b) swap(a,b);
            for (int k=S;k<N;++k) if (slots[k-S]==pair{a,b}) return pair{k,-1};
            return pair{a,b};
        };
        set<Double> pairs;
        for (int k=0;k<N;++k) {
            auto [i,j]=k<S?pair{k,k}:slots[k-S];
            for (auto [a,c]:use[i]) for (auto [b,d]:use[j]) {
                auto [r,s]=code(a,b);
                auto [u,v]=code(c,d);
                if (s<0 || v<0) pairs.insert({k,r,s,u,v});
            }
        }
        paired.assign(pairs.begin(),pairs.end());
    }

    // A true vacant-boundary column requires both input boundaries vacant.
    Profile join(const Profile &x,const Profile &y,int unit) const {
        Profile z;
        z.t=max(x.t,y.t);
        int bonus=unit*x.t*y.t;
        for (auto [k,i,j]:single) {
            if (x.v[i]!=missing && y.v[j]!=missing)
                z.v[k]=max(z.v[k],x.v[i]+y.v[j]+bonus);
        }
        for (auto [k,a,b,c,d]:paired) {
            int l=x.total(a,b),r=y.total(c,d);
            if (l==missing || r==missing) continue;
            int value=l+r+2*bonus;
            if (k<S) value=(value+(value>0))/2;
            z.v[k]=max(z.v[k],value);
        }
        z.normalize();
        return z;
    }

    // The second argument may have a reserved rather than a genuinely
    // vacant boundary. Keep only unrestricted outputs, then reserve two
    // jumps afresh. Previously added arms are now part of the boundary.
    Profile soft(const Profile &x,const Profile &y,int unit) const {
        auto z=join(x,y,unit);
        for (int i=0;i<S;i+=2)
            z.v[i+1]=z.v[i]==missing?missing:z.v[i]-2*unit;
        for (int k=S;k<N;++k) {
            auto [i,j]=slots[k-S];
            if (i%2 || j%2) z.v[k]=missing;
        }
        z.normalize();
        return z;
    }
};
} // namespace
