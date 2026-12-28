// A cheaper first-kind table can cover a more expensive branch.
// Retain the largest charge of a preimage, including any neutral
// children suppressed after the list of optional sides was fixed.
Grid original;
vector<int> delegateId,upperMass;
using SideKey=array<int,3>;
map<const Rule*,map<SideKey,int>> sideCost;
SideKey side_key(const Kids& v){
    SideKey z{};
    check(v.size()<=3);
    for(size_t i=0;i<v.size();++i)z[i]=v[i]+1;
    sort(z.begin(),z.end());
    return z;
}
void charges(){
    delegateId.resize(T.size(),-1);
    upperMass.resize(T.size(),0);
    for(int q=0;q<types;++q)for(int i:original[q]){
        int j=-1;
        for(int z:freeSet[q])if(marks[z].atom==marks[i].atom&&T[i].above(T[z])){
            if(z==i){j=z;break;}
            if(j<0||upperMass[z]>=marks[i].mass)j=z;
        }
        check(j>=0);
        delegateId[i]=j;
        upperMass[j]=max(upperMass[j],marks[i].mass);
    }
    int high=0,baseMax=0,resetMax=0;
    auto maximum=[](int tag){
        int u=0;
        if(tag>=0)for(int i:original[tag])u=max(u,marks[i].mass);
        return u;
    };
    for(const auto& r:rules){
        auto& tab=sideCost[&r];
        Kids opts;
        for(int tag:r.optional)for(int i:original[tag])opts.push_back(i);
        int side=0,single=0;
        for(int i:opts)single=max(single,marks[i].mass);
        for(const auto& v:sides(opts,true)){
            int w=0;
            for(int i:v)w+=marks[i].mass;
            high=max(high,w);
            side=max(side,w);
            check(w<=11);
            for(int mask=0;mask<(1<<v.size());++mask){
                Kids u;
                for(int t=0;t<int(v.size());++t)if((mask>>t)&1)
                    u.push_back(delegateId[v[t]]);
                int& c=tab[side_key(u)];
                c=max(c,w);
            }
        }
        int fixed=(r.a<0?single:maximum(r.a))+maximum(r.b);
        int base=(!role(r.q,0)&&r.q!=Rt)+fixed+side;
        // An inclusion-minimal positive group either is a singleton,
        // or splits into two proper parts with no positive subgroup.
        int extra=max(single,2*side);
        check(base<=32&&base+extra<=53);
        baseMax=max(baseMax,base);
        resetMax=max(resetMax,base+extra);
    }
    cout<<"side maximum "<<high<<" base "<<baseMax<<" reset "<<resetMax<<endl;
}
int charge(const Rule& r,Kids x,int fixed){
    if(x.empty())return 0;
    int v=0;
    for(int j=0;j<fixed;++j){
        v+=upperMass[x.back()];
        x.pop_back();
    }
    auto& tab=sideCost.at(&r);
    auto it=tab.find(side_key(x));
    // A context newly admitted by the weaker representative has
    // no actual input unless it has a preimage in the table above.
    int w=it==tab.end()?11:it->second;
    return v+w;
}
