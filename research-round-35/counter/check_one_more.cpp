// OneMore.md. Force one more black vertex to be vacant within distance 28.
#define BRANCH_LIBRARY
#define CLEAR_HIGH
#include "check_branches.cpp"

namespace {
constexpr int radius = 28;
using Count = uint64_t;

void inc(Count& x) {
    assert(x < UINT64_MAX);
    ++x;
}

// Keep only fields used when a completed child on the distinguished path is added.
Sets project(const Sets& all) {
    Sets data;
    for (int k = 0; k < count_types; ++k)
        for (int i = 0; i < 5; ++i)
            for (Row a : all[k][i]) {
                a.name.clear();
                a.blocked = false;
                a.path.fill(missing);
                if (a.mark != W0 && a.mark != B0 && a.mark != BE16) a.mark = Nil;
                keep(data[k][i], a);
            }
    return data;
}

template<class Send>
void start_path(const Sets& data, Send send) {
    // One here denotes *any* black root below a white parent.
    for (auto [l, d] : array<pair<Type, Type>, 2>{{{First, One}, {Many, Complete}}})
        for (const auto& family : data[l])
            for (const Row& a : family) {
                Row c;
                c.t = a.t;
                send(d, c);
            }
}

Row extend_path(const Row& a, const Row& b, Type l, Type r, Type out) {
    assert(b.mark == Nil && b.name.empty());
    Row c;
    if (r == Complete) {
        // A black child is attached last. Both ends may be occupied.
        Table t = b.t;
        drop_star(t);
        c.t = product(a.t, t);
    } else {
        c = combine_rows(a, b, l, r);
    }
    // Extend the E,F rule from D=4 to an arbitrary lower bound on F.D.
    if (l == First && r == White && a.mark == BE16)
        c.path[4] = add(b.t.f[2], 2 * ((a.residue() + 3) % 5) - 4);
    if (l == White && r == One && a.mark == W0 && b.path[4] != missing) {
        for (int h : {2, 4, 11, 14, 15}) c.t.f[h] = max(c.t.f[h], b.path[4]);
        c.t.f[10] = max(c.t.f[10], add(10, b.path[4]));
        refresh_sums(c.t);
    }
    c.blocked = false;
    c.path[3] = missing;
    if (out != One) c.path[4] = missing;
    return c;
}

template<class Send>
void advance_path(const Sets& data, const Sets& part, Send send) {
    auto apply = [&](Type l, Type r, Type out) {
        for (const auto& av : data[l]) for (const auto& bv : part[r])
            for (const Row& a : av) for (const Row& b : bv)
                send(out, extend_path(a, b, l, r, out));
    };
    apply(White, One, White);
    apply(Free, White, One);
    apply(First, White, One);
    apply(Many, White, One);
    apply(One, White, Complete);
    apply(Many, White, Complete);
    apply(One, Complete, One);
    apply(Many, Complete, One);
    apply(Complete, Complete, Complete);
}

void report_bound(const Sets& s, Type k) {
    array<int, 5> low{};
    low.fill(10000);
    Count n = 0;
    for (int i = 0; i < 5; ++i) {
        for (const auto& a : s[k][i]) {
            inc(n);
            assert(a.residue() == i && a.name.empty() && a.mark == Nil);
            for (int j = 0; j < slots; ++j) {
                int x = a.t.f[j], mult = j < singles ? 1 : 2;
                assert(x == missing || (-180 <= x && x <= 180 && (x - 2 * i * mult) % 5 == 0));
            }
            for (int x : a.path) assert(x == missing || (-180 <= x && x <= 180));
            if (k == One) continue;
            int v = margin(a.t, 0);
            assert(v >= (k == White ? -1 : 4));
            low[i] = min(v, low[i]);
        }
    }
    cout << "path " << array{"White", "Free", "One", "Many", "Fixed", "First", "Complete"}[k]
         << " " << n;
    if (k != One) for (int v : low) cout << " " << v;
    cout << endl;
}

void verify_path(const Sets& data) {
    Sets upto, previous;
    start_path(data, [&](Type d, const Row& c) { keep(upto[d][c.residue()], c); });
    Sets fresh = upto;
    Count work = 0;
    truncate_values = true;
    for (int h = 1; h <= radius; ++h) {
        if (h == radius) previous = upto;
        Sets next;
        advance_path(data, fresh, [&](Type out, const Row& c) {
            inc(work);
            int i = c.residue();
            if (!covered(upto[out][i], c)) keep(next[out][i], c);
        });
        for (Type k : {White, One, Complete})
            for (int i = 0; i < 5; ++i)
                for (const auto& a : next[k][i]) keep(upto[k][i], a);
        fresh = std::move(next);
    }
    for (Type k : {White, One, Complete}) report_bound(upto, k);
    cout << "radius " << radius << " products " << work << endl;
    truncate_values = false;
    Count audit = 0;
    auto check = [&](Type d, const Row& c) {
        inc(audit);
        assert(covered(upto[d][c.residue()], c));
    };
    start_path(data, check);
    advance_path(data, previous, check);
    cout << "last layer and initial " << audit << endl;
}
}  // namespace

int main() {
    prepare_branches();
#ifdef REVERSE_PATH
    reverse(rules.begin(), rules.end());
    for (auto& v : on_left) reverse(v.begin(), v.end());
    for (auto& v : on_right) reverse(v.begin(), v.end());
#endif
    auto all = generate();
    verify(all);
    verify_path(project(all));
    return 0;
}
