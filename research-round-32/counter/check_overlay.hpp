// check_subdivide.cpp の規則を使い、元点上の辺を任意に加える場合を調べる。
// 一つの部分に対する二表を組で覆う。単一の表で持つ語どうしの和とは別である。

Table better(Table a, const Table& b) {
    for (int i = 0; i < slots; ++i) a.f[i] = max(a.f[i], b.f[i]);
    return a;
}

struct Two {
    Table first, second;
    bool covers(const Two& p) const {
        return first.covers(p.first) && second.covers(p.second);
    }
};

using Twos = vector<Two>;

bool keep(Twos& family, const Two& p) {
    for (const auto& q : family)
        if (q.covers(p)) return false;
    erase_if(family, [&](const auto& q) { return p.covers(q); });
    family.push_back(p);
    return true;
}

void expect(const Twos& family, const Two& p) {
    assert(any_of(family.begin(), family.end(), [&](const auto& q) { return q.covers(p); }));
    ++inclusions;
}

const Table mark = vertex(0, -16), tip = vertex(8, 4);

// P, X での第二表は、割り当てられた子の道の二歩先に空点が一つ以上ある。
Two to_mark(const Table& p) {
    Table side = join(c, p);
    return {join(m, side), join(m, reserve(side, true))};
}

Two append_mark(const Two& p, const Two& q) {
    return {join(p.first, q.first),
            better(join(p.second, q.first), join(p.first, q.second))};
}

// E の第二表は元点根が占有で、上記の空点がないときに追加で 4/5 手を引く。
Two from_pending(const Two& p) {
    return {p.first, better(p.second, reserve(p.first, false, 16))};
}

Table to_cover(const Two& p) {
    return better(join(tip, join(m, p.first)), join(c, join(m, p.second)));
}

struct Overlay {
    Family B, F, R, Y;
    Twos P, X, E;
};

Overlay generate_overlay() {
    assert(truncate_values);
    Overlay d;
    const Table stub = join(m, tip);
    d.B = {b};
    d.F = {mark};
    for (;;) {
        bool changed = false;
        // 同じ族に加える操作は更新前のコピーを使う。
        for (const auto& p : Family(d.B))
            for (const auto& q : d.Y)
                changed |= keep(d.B, join(p, q));
        for (const auto& p : Family(d.F))
            for (const auto& q : d.Y)
                changed |= keep(d.F, join(p, q));
        for (const auto& p : d.B) changed |= keep(d.P, {p, Table()});
        for (const auto& p : Twos(d.P))
            for (const auto& q : d.X)
                changed |= keep(d.P, append_mark(p, q));
        for (const auto& p : d.P) {
            changed |= keep(d.R, join(p.first, stub));
            changed |= keep(d.E, from_pending(p));
        }
        for (const auto& p : Family(d.R))
            changed |= keep(d.R, join(p, stub));
        for (const auto& p : d.R) changed |= keep(d.E, {p, p});
        for (const auto& p : d.F) changed |= keep(d.X, to_mark(p));
        for (const auto& p : d.E) changed |= keep(d.Y, to_cover(p));
        if (!changed) return d;
    }
}

void verify_overlay(const Overlay& d) {
    assert(!truncate_values);
    const Table stub = join(m, tip);
    expect(d.B, b);
    expect(d.F, mark);
    for (const auto& p : d.B) {
        for (const auto& q : d.Y) expect(d.B, join(p, q));
        expect(d.P, {p, Table()});
    }
    for (const auto& p : d.F) {
        for (const auto& q : d.Y) expect(d.F, join(p, q));
        expect(d.X, to_mark(p));
    }
    for (const auto& p : d.P) {
        for (const auto& q : d.X) expect(d.P, append_mark(p, q));
        expect(d.R, join(p.first, stub));
        expect(d.E, from_pending(p));
    }
    for (const auto& p : d.R) {
        expect(d.R, join(p, stub));
        expect(d.E, {p, p});
    }
    for (const auto& p : d.E) expect(d.Y, to_cover(p));
}

Table inner_root(const Two& p, const Table& q, bool near) {
    auto at = [&](const Table& half, const Table& point) {
        Table left = join(m, half), right = join(point, q);
        return near ? join(left, right) : join(right, left);
    };
    return better(at(p.first, tip), at(p.second, c));
}

void overlay() {
    const Overlay d = generate_overlay();
    cout << "overlay " << d.B.size() << " " << d.F.size() << " " << d.P.size()
         << " " << d.R.size() << " " << d.E.size() << " " << d.X.size()
         << " " << d.Y.size() << '\n';
    truncate_values = false;
    verify_overlay(d);
    // 五辺の道を切った側の長さ四の枝も Y の下界で覆える。
    expect(d.Y, join(c, join(m, join(c, mark))));
    cout << "inclusions " << inclusions << '\n';
    array<int, 8> minima;
    minima.fill(1000);
    array<int, 8> counts{};
    auto test = [&](int k, const Table& p) {
        int value = margin(p);
        assert(value > 0);
        minima[k] = min(minima[k], value);
        ++counts[k];
    };
    for (const auto& p : d.E) test(0, p.second);
    for (const auto& p : d.F)
        for (const auto& q : d.Y)
            test(1, join(p, q));
    for (size_t i = 0; i < d.E.size(); ++i) {
        const auto& p = d.E[i];
        for (bool near : {true, false}) {
            for (const auto& q : d.F) test(2, inner_root(p, q, near));
            // 両側が色 c。道の二通りの向きを両方試す。
            for (size_t j = i; j < d.E.size(); ++j) {
                const auto& q = d.E[j];
                test(3, better(inner_root(p, q.second, near),
                               inner_root(q, p.second, !near)));
            }
        }
    }
    auto arm = [&](const Table& p) {
        Table h = join(c, p), i = join(m, h), j = join(c, i);
        test(4, join(h, join(m, join(c, mark))));
        test(5, join(i, join(c, mark)));
        test(6, join(j, mark));
        test(7, join(mark, j));
    };
    for (const auto& p : d.E) arm(p.second);
    for (const auto& p : d.F) arm(p);
    for (int k = 0; k < 8; ++k)
        cout << "root " << k << " " << counts[k] << " minimum " << minima[k] << '\n';
}
