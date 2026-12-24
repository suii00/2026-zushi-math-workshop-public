// Gale's Nim, ending with one nonempty heap. Rebuild every losing position
// below 1024 and compare exact continuation sets for prefixes of 1..6 digits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

#include <vector>

using Heaps = std::array<unsigned,4>;
using Word = std::uint64_t;

class TripleIndex {
    unsigned stride;
    std::vector<Word> bits;
public:
    explicit TripleIndex(unsigned limit)
        : stride((limit+63)/64), bits(limit*(limit+1)/2*stride) {}
    Word* row(unsigned a, unsigned b) {
        return bits.data()+(b*(b+1)/2+a)*stride;
    }
    void add(unsigned a, unsigned b, unsigned c) {
        row(a,b)[c/64] |= Word(1)<<(c%64);
        row(a,c)[b/64] |= Word(1)<<(b%64);
        row(b,c)[a/64] |= Word(1)<<(a%64);
    }
};

bool reaches_losing_three(const Heaps& x) {
    unsigned total = 0;
    for (auto h: x) total ^= h-1;
    for (auto h: x) if (total==(h-1)) return true;
    return false;
}

// With two fixed positive heaps and one zero, the completing heap must be
// 1+((a-1) XOR (b-1)). With three positive fixed heaps, the unique
// completing heap is the mex of completions after decreasing a fixed heap.
class CompletionMex {
    static constexpr unsigned width=1024;
    static constexpr unsigned words=width/64;
    std::vector<Word> bits;
    Word* row(unsigned a, unsigned b) {
        return bits.data()+(b*(b+1)/2+a)*words;
    }
public:
    CompletionMex(): bits(width*(width+1)/2*words) {
        for(unsigned b=1;b<width;++b) for(unsigned a=1;a<=b;++a) {
            unsigned d=1+((a-1)^(b-1));
            if(d<width) row(a,b)[d/64] |= Word(1)<<(d%64);
        }
    }
    unsigned advance(unsigned a,unsigned b,unsigned c) {
        Word* ab=row(a,b); Word* ac=row(a,c); Word* bc=row(b,c);
        for(unsigned j=0;j<words;++j) {
            Word unused=~(ab[j]|ac[j]|bc[j]);
            if(!unused) continue;
            Word first_bit=unused & -unused;
            ab[j]|=first_bit; ac[j]|=first_bit; bc[j]|=first_bit;
            return 64*j+__builtin_ctzll(unused);
        }
        return width;
    }
};

struct PrefixSets {
    unsigned width, suffix_width, first_values;
    std::vector<std::vector<unsigned>> sets;
    PrefixSets(unsigned w,unsigned suffix=5,unsigned first=0)
        : width(w), suffix_width(suffix), first_values(first?first:1u<<w),
          sets(first_values*(1u<<(3*w))) {}
    void record(const Heaps& x) {
        unsigned q[4], prefix=0, suffix=0;
        for (unsigned i=0;i<4;++i) {
            q[i]=x[i]>>width;
            if (q[i]>=(1u<<suffix_width)) return;
            unsigned low=x[i]%(1u<<width);
            if (i==0 && low>=first_values) return;
            if(i==0) prefix=low;
            else prefix=prefix*(1u<<width)+low;
            suffix |= q[i]<<(5*i);
        }
        if (q[0]>0 && q[0]<q[1] && q[1]<q[2] && q[2]<q[3] && q[3]>=(1u<<(suffix_width-1)))
            sets[prefix].push_back(suffix);
    }
};

int main() {
    constexpr unsigned limit=1024;
    TripleIndex blocked(limit);
    std::vector<PrefixSets> prefixes;
    std::vector<PrefixSets> short_suffixes;
    for (unsigned width=1;width<=5;++width) {
        prefixes.emplace_back(width);
        short_suffixes.emplace_back(width,4);
    }
    short_suffixes.emplace_back(6,4,16);
    CompletionMex independent;
    std::uint64_t triple_checks=0;
    std::uint64_t count=0, small_count=0;
    constexpr unsigned small=16;
    std::vector<bool> small_losing(small*small*small*small);
    auto pack=[](const Heaps& x) {
        return ((x[0]*small+x[1])*small+x[2])*small+x[3];
    };
    for (unsigned a=1;a<limit;++a) {
        for (unsigned b=a;b<limit;++b) {
            const Word* ab=blocked.row(a,b);
            for (unsigned c=b;c<limit;++c) {
                unsigned predicted=independent.advance(a,b,c);
                ++triple_checks;
                if ((ab[c/64]>>(c%64))&1) {
                    assert(predicted<c || predicted==limit);
                    continue;
                }
                const Word* ac=blocked.row(a,c);
                const Word* bc=blocked.row(b,c);
                bool found=false;
                for (unsigned j=c/64;!found && j<limit/64;++j) {
                    Word options=~(ab[j]|ac[j]|bc[j]);
                    if (j==c/64) options &= (~Word(0))<<(c%64);
                    while (options) {
                        unsigned d=64*j+__builtin_ctzll(options);
                        options &= options-1;
                        Heaps x={a,b,c,d};
                        if (reaches_losing_three(x)) continue;
                        assert(predicted==d);
                        ++count;
                        if (d<small) small_losing[pack(x)]=true;
                        blocked.add(a,b,c); blocked.add(a,b,d);
                        blocked.add(a,c,d); blocked.add(b,c,d);
                        for (auto& p:prefixes) p.record(x);
                        for (auto& p:short_suffixes) p.record(x);
                        found=true;
                        break;
                    }
                }
                assert(found==(c<=predicted && predicted<limit));
            }
        }
    }
    // Independent, direct legal-move recursion, built in lexicographic order.
    std::vector<bool> direct(small_losing.size());
    for (unsigned a=0;a<small;++a) for (unsigned b=a;b<small;++b)
        for (unsigned c=b;c<small;++c) for (unsigned d=c;d<small;++d) {
            Heaps x={a,b,c,d};
            bool winning=false;
            if (c>0) for(unsigned i=0;i<4 && !winning;++i)
                for (unsigned h=0;h<x[i];++h) {
                    auto y=x; y[i]=h; std::sort(y.begin(),y.end());
                    if (direct[pack(y)]) {winning=true;break;}
                }
            direct[pack(x)]=!winning;
            if (a>0) { assert(direct[pack(x)]==small_losing[pack(x)]); ++small_count; }
        }
    std::vector<const std::vector<unsigned>*> ordered;
    for (auto it=prefixes.rbegin();it!=prefixes.rend();++it) {
        std::uint64_t selected=0;
        for (auto& set:it->sets) {
            std::sort(set.begin(),set.end());
            selected+=set.size();
            ordered.push_back(&set);
        }
        std::sort(ordered.begin(),ordered.end(),[](auto a,auto b){return *a<*b;});
        ordered.erase(std::unique(ordered.begin(),ordered.end(),
                                   [](auto a,auto b){return *a==*b;}),ordered.end());
        std::cout<<"width="<<it->width<<" selected="<<selected
                 <<" cumulative_distinct="<<ordered.size()<<"\n";
        if(it->width==5) { assert(selected==25471269);assert(ordered.size()==1048576); }
    }
    auto table_order=[](auto a,auto b){return *a<*b;};
    auto table_equal=[](auto a,auto b){return *a==*b;};
    auto four_digit_order=[&](bool sample) {
        std::vector<const std::vector<unsigned>*> tables;
        for(auto& group:short_suffixes) {
            if((group.width==6)!=sample) continue;
            for(auto& v:group.sets) {
                std::sort(v.begin(),v.end());
                tables.push_back(&v);
            }
        }
        std::sort(tables.begin(),tables.end(),table_order);
        tables.erase(std::unique(tables.begin(),tables.end(),table_equal),tables.end());
        return tables;
    };
    auto old=four_digit_order(false), added=four_digit_order(true);
    unsigned extra=0;
    auto cursor=old.begin();
    for(auto a:added) {
        while(cursor!=old.end() && **cursor<*a) ++cursor;
        if(cursor==old.end() || *a!=**cursor) ++extra;
    }
    std::cout<<"four_digit_old="<<old.size()<<" six_bit_sample="<<added.size()
             <<" new_on_four_digit_suffixes="<<extra<<" certified_total="<<ordered.size()+extra<<"\n";
    std::cout<<"independent_completion_mex_triples="<<triple_checks<<"\n";
    assert(count==38236185);
    std::cout<<"positive_losing="<<count<<" direct_comparisons="<<small_count<<"\n";
}
