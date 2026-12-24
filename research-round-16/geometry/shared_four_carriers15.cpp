// Exact two-carrier cell test for two selected triple lines of a shared four/four configuration.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>

using Wide = __int128_t;
using UnsignedWide = __uint128_t;
using Point = std::array<int64_t, 3>;
using WidePoint = std::array<Wide, 3>;
using Mask = uint32_t;
using Word = uint64_t;
constexpr int nlines = 153, ndeletions = 6783, nwords = (ndeletions + 63)/64;
using Block = std::array<Word, nwords>;

Point original[21], lines[nlines], intersection[nlines][nlines];
Mask deleted[ndeletions], old_on[nlines], before_rank[nlines][6];
int8_t old_score[ndeletions][nlines], original_step[nlines][nlines];
int16_t original_cut[nlines][nlines];
uint16_t width[nlines], rich[nlines], ranks[nlines][nlines];
int point_id[nlines][nlines];
std::vector<std::array<int8_t, nlines>> signs(1);
std::vector<int> rich_incidence(1);
std::vector<std::vector<int>> groups[nlines];
std::vector<int> constants[nlines];
Block allowed[nlines][17], triple_role[nlines][13], exterior_role[nlines][6][3][13];

int sign(Wide x) { return (x > 0) - (x < 0); }
int population(Mask x) { return __builtin_popcount(x); }
int side(Point l, Point p) {
    return sign(Wide(l[0])*p[0] + Wide(l[1])*p[1] + Wide(l[2])*p[2]);
}
bool before(Point p, Point q) {
    Wide x = Wide(p[0])*q[2] - Wide(q[0])*p[2];
    return x ? x < 0 : Wide(p[1])*q[2] < Wide(q[1])*p[2];
}
WidePoint cross(Point u, Point v) {
    return {Wide(u[1])*v[2]-Wide(u[2])*v[1], Wide(u[2])*v[0]-Wide(u[0])*v[2],
            Wide(u[0])*v[1]-Wide(u[1])*v[0]};
}
Wide gcd(Wide a, Wide b) {
    while (b) { Wide r = a%b; a = b; b = r; }
    return a;
}
Wide magnitude(Wide a) { return a < 0 ? -a : a; }
Point join(Point a, Point b) {
    auto values = cross(a, b);
    Wide d = gcd(gcd(magnitude(values[0]), magnitude(values[1])), magnitude(values[2]));
    assert(d);
    for (int i = 2; i >= 0; --i)
        if (values[i]) { if (values[i] < 0) d = -d; break; }
    Point result;
    for (int i = 0; i < 3; ++i) {
        Wide v = values[i]/d;
        assert(v >= INT64_MIN && v <= INT64_MAX);
        result[i] = static_cast<int64_t>(v);
    }
    return result;
}

struct Fraction { Wide n, d; };
// Continued fractions compare positive ratios when a product would exceed 128 bits.
int compare_positive(UnsignedWide a, UnsignedWide b, UnsignedWide c, UnsignedWide d) {
    int direction = 1;
    for (;;) {
        auto x = a/b, y = c/d;
        if (x != y) return x < y ? -direction : direction;
        a %= b; c %= d;
        if (!a || !c) return !a ? (!c ? 0 : -direction) : direction;
        std::swap(a, b);
        std::swap(c, d);
        direction = -direction;
    }
}
int compare(Fraction a, Fraction b) {
    Wide x, y;
    if (!__builtin_mul_overflow(a.n, b.d, &x) && !__builtin_mul_overflow(b.n, a.d, &y))
        return (x > y) - (x < y);
    int sa = sign(a.n), sb = sign(b.n);
    if (sa != sb) return sa < sb ? -1 : 1;
    return sa*compare_positive(magnitude(a.n), a.d, magnitude(b.n), b.d);
}

void read_input(const char* filename) {
    FILE* file = std::fopen(filename, "rb");
    assert(file);
    auto read = [&](auto& buffer) {
        assert(std::fread(&buffer, 1, sizeof(buffer), file) == sizeof(buffer));
    };
    read(original); read(lines); read(intersection); read(deleted);
    read(old_score); read(original_step); read(original_cut); read(width);
    read(rich); read(old_on); read(before_rank); read(ranks);
    std::fclose(file);
    std::map<Point, int> ids;
    for (int i = 0; i < nlines; ++i) for (int j = 0; j < nlines; ++j) {
        Point p = intersection[i][j];
        if (!p[2]) continue;
        auto [it, inserted] = ids.emplace(p, static_cast<int>(signs.size()));
        point_id[i][j] = it->second;
        if (inserted) {
            std::array<int8_t, nlines> row;
            int nr = 0;
            for (int t = 0; t < nlines; ++t) {
                row[t] = side(lines[t], p);
                if (rich[t] && !row[t]) ++nr;
            }
            signs.push_back(row);
            rich_incidence.push_back(nr);
        }
    }
}

void prepare_deletion_masks() {
    for (int i = 0; i < nlines; ++i) {
        groups[i].resize(width[i]/2);
        for (int l = 0; l < nlines; ++l) {
            if (original_cut[i][l] < 0) constants[i].push_back(l);
            else groups[i][original_cut[i][l]/2].push_back(l);
        }
        for (int d = 0; d < ndeletions; ++d) {
            int score = old_score[d][i], kept = population(old_on[i] & ~deleted[d]);
            Word bit = Word(1) << (d%64);
            for (int s = -8; s <= 8; ++s)
                if (std::abs(score+s) >= 2) allowed[i][s+8][d/64] |= bit;
            if (kept < 2) continue;
            for (int s = -6; s <= 6; ++s) {
                int floor = 100;
                for (int delta : {-2, 0, 2}) {
                    int value = std::abs(score+s+delta);
                    if (value >= 3) floor = std::min(floor, value);
                }
                if (kept+2 > floor) triple_role[i][s+6][d/64] |= bit;
                for (int rank = 0; rank <= population(old_on[i]); ++rank) {
                    int old_ray = kept-2*population(before_rank[i][rank] & ~deleted[d]);
                    for (int v = 0; v < 3; ++v)
                        if (std::abs(old_ray+2*v-2) > floor)
                            exterior_role[i][rank][v][s+6][d/64] |= bit;
                }
            }
        }
    }
}

bool independent_axis(int axis, const std::array<int8_t,nlines>& scores, Block& start) {
    bool nonempty = false;
    std::array<Word,nlines> low, on, high, tails;
    for (int w = 0; w < nwords; ++w) {
        Word first = start[w];
        if (!first) continue;
        for (int l : constants[axis])
            first &= allowed[l][8+scores[l]+original_step[axis][l]][w];
        if (!first) { start[w] = 0; continue; }
        int n = 0;
        for (const auto& group : groups[axis]) {
            Word lmask = first, omask = first, hmask = first;
            for (int l : group) {
                int x = 8+scores[l], v = original_step[axis][l];
                lmask &= allowed[l][x-v][w];
                omask &= allowed[l][x][w];
                hmask &= allowed[l][x+v][w];
            }
            low[n] = lmask; on[n] = omask; high[n] = hmask; ++n;
        }
        Word suffix = first;
        for (int i = n-1; i >= 0; --i) { tails[i] = suffix; suffix &= low[i]; }
        Word result = suffix, prefix = first;
        for (int i = 0; i < n; ++i) {
            result |= prefix & tails[i] & on[i];
            prefix &= high[i];
            result |= prefix & tails[i];
        }
        start[w] = result;
        nonempty |= result != 0;
    }
    return nonempty;
}

struct Cut { int index, step; };
struct Row {
    Point line;
    Cut cut[2];
    Mask positive = 0, negative = 0, original_on = 0;
    int score = 0, fresh_on = 0;
};

bool restrict_interval(int& lo, int& hi, Cut cut, int wanted, int strict) {
    int direction = cut.step*wanted;
    if (cut.index < 0) return direction >= strict;
    if (direction == 1) lo = std::max(lo, cut.index+strict);
    else hi = std::min(hi, cut.index-strict);
    return lo <= hi;
}

class BaseLines {
    std::vector<Row> rows;
    int cell_count[2];
public:
    BaseLines(int a, int b, int k, int l) {
        std::array<Point,27> points;
        std::copy(original, original+21, points.begin());
        std::array<Point,6> fresh = {intersection[a][k], intersection[a][l],
            intersection[b][k], intersection[b][l], intersection[a][b], intersection[k][l]};
        std::copy(fresh.begin(), fresh.end(), points.begin()+21);
        std::set<Point> all;
        for (int i = 0; i < 27; ++i)
            for (int j = 0; j < i; ++j) all.insert(join(points[i], points[j]));
        for (Point eq : all) {
            Row row;
            row.line = eq;
            for (int i = 0; i < 27; ++i) {
                int s = side(eq, points[i]);
                row.score += s;
                if (i < 21) {
                    if (s > 0) row.positive |= 1u << i;
                    else if (s < 0) row.negative |= 1u << i;
                    else row.original_on |= 1u << i;
                } else if (!s) ++row.fresh_on;
            }
            rows.push_back(row);
        }
        for (int p = 0; p < 2; ++p) {
            Point axis = lines[p ? b : a];
            std::vector<std::pair<Fraction,int>> cuts;
            for (int i = 0; i < static_cast<int>(rows.size()); ++i) {
                Row& row = rows[i];
                WidePoint v = cross(axis, row.line);
                if (!v[2]) { row.cut[p] = {-1, side(row.line, fresh[4])}; continue; }
                Fraction t = {v[axis[1] ? 0 : 1], v[2]};
                if (t.d < 0) { t.n = -t.n; t.d = -t.d; }
                Wide slope = axis[1] ? (Wide(row.line[0])*axis[1]-Wide(row.line[1])*axis[0])*axis[1] : row.line[1];
                assert(slope);
                row.cut[p] = {-2, sign(slope)};
                cuts.push_back({t, i});
            }
            std::sort(cuts.begin(), cuts.end(), [](auto x, auto y) {return compare(x.first,y.first) < 0;});
            int index = -1;
            Fraction last{0,1};
            for (auto [t,i] : cuts) {
                if (index < 0 || compare(last,t) != 0) { index += 2; last = t; }
                rows[i].cut[p].index = index;
            }
            cell_count[p] = index+2;
        }
    }

    bool possible(int d) const {
        int lo[2] = {0,0}, hi[2] = {cell_count[0]-1, cell_count[1]-1};
        std::array<std::pair<const Row*,int>,351> active;
        size_t count = 0;
        Mask mask = deleted[d];
        for (const Row& row : rows) {
            if (row.fresh_on + population(row.original_on & ~mask) < 2) continue;
            int t = row.score-population(row.positive & mask)+population(row.negative & mask);
            int x = std::abs(t);
            if (x > 4) continue;
            if (!x) return false;
            active[count++] = {&row,t};
            if (x <= 2) for (int p = 0; p < 2; ++p)
                if (!restrict_interval(lo[p],hi[p],row.cut[p],t > 0 ? 1 : -1,x == 1)) return false;
        }
        int a = (hi[1]-lo[1] < hi[0]-lo[0]), b = 1-a;
        for (int cell = lo[a]; cell <= hi[a]; ++cell) {
            int left = lo[b], right = hi[b];
            bool valid = true;
            for (size_t i = 0; i < count; ++i) {
                auto [row,t] = active[i];
                Cut c = row->cut[a];
                int v = t+c.step*(c.index < 0 ? 1 : (cell > c.index)-(cell < c.index));
                int x = std::abs(v);
                if (x <= 1 || (x <= 3 && !restrict_interval(left,right,row->cut[b],v > 0 ? 1 : -1,x == 2))) {
                    valid = false;
                    break;
                }
            }
            if (valid) return true;
        }
        return false;
    }
};

struct Counts { uint64_t layouts = 0, eligible = 0, deletions = 0; };

void check_layout(int a, int b, int l, int k, Counts& counts) {
    int x = point_id[a][b], p = point_id[l][k];
    int ia = point_id[a][l], ib = point_id[b][l], ja = point_id[a][k], jb = point_id[b][k];
    if (!p || p == ia || p == ib) return;
    ++counts.layouts;
    std::array<int8_t,nlines> scores;
    for (int i = 0; i < nlines; ++i)
        scores[i] = signs[x][i]+signs[p][i]+signs[ia][i]+signs[ib][i]+signs[ja][i]+signs[jb][i];
    bool exterior_forced = rich_incidence[p] == rich[l]+rich[k];
    int vl = 2-int(before(intersection[a][l],intersection[l][k]))-int(before(intersection[b][l],intersection[l][k]));
    int vk = 2-int(before(intersection[a][k],intersection[l][k]))-int(before(intersection[b][k],intersection[l][k]));
    Block candidates;
    bool any = false;
    for (int w = 0; w < nwords; ++w) {
        candidates[w] = triple_role[l][6+scores[l]][w] & triple_role[k][6+scores[k]][w];
        if (exterior_forced)
            candidates[w] &= exterior_role[l][ranks[l][k]][vl][6+scores[l]][w] |
                             exterior_role[k][ranks[k][l]][vk][6+scores[k]][w];
        any |= candidates[w] != 0;
    }
    if (!any || !independent_axis(a,scores,candidates) || !independent_axis(b,scores,candidates)) return;
    ++counts.eligible;
    BaseLines base(a,b,l,k);
    for (int w = 0; w < nwords; ++w) while (candidates[w]) {
        int d = 64*w + __builtin_ctzll(candidates[w]);
        candidates[w] &= candidates[w]-1;
        ++counts.deletions;
        assert(d < ndeletions && !base.possible(d));
    }
}

int main(int argc, char** argv) {
    assert(argc == 3);
    read_input(argv[1]);
    prepare_deletion_masks();
    int minimum_rich = std::atoi(argv[2]);
    Counts counts;
    for (int a = 0; a < nlines; ++a) for (int b = a+1; b < nlines; ++b) {
        if (!point_id[a][b] || rich[a]+rich[b] < minimum_rich) continue;
        std::vector<int> valid;
        for (int i = 0; i < nlines; ++i)
            if (point_id[a][i] && point_id[b][i] && point_id[a][i] != point_id[b][i]) valid.push_back(i);
        for (size_t i = 0; i < valid.size(); ++i)
            for (size_t j = i+1; j < valid.size(); ++j) check_layout(a,b,valid[i],valid[j],counts);
    }
    std::printf("layouts %llu, eligible layouts %llu, tested deletion/layout pairs %llu, survivors 0\n",
                static_cast<unsigned long long>(counts.layouts), static_cast<unsigned long long>(counts.eligible),
                static_cast<unsigned long long>(counts.deletions));
}
