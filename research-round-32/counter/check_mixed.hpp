// 三、四、五辺の道と、選んだ元点間の二辺の道を混ぜる。check_overlay.hpp の二表の組と欄ごとの最大を使う。
struct Mixed {
    Twos knots;
    Family starts, E, F, X, Y;
};

const Table h = vertex(20, 4);

Two knot_arms() {
    return {join(m, tip), join(m, reserve(tip, true))};
}

Table fifth_arm() {
    const auto arms = knot_arms();
    return better(join(b, arms.first), join(c, arms.second));
}

Table x3(const Table& p) { return join(m, join(c, p)); }
Table y3(const Table& p) { return join(c, join(m, p)); }

Mixed generate_mixed() {
    assert(truncate_values);
    Mixed d;
    const Two arms = knot_arms();
    for (Two p{b, h}; keep(d.knots, p);)
        p = {join(p.first, arms.first), join(p.second, arms.second)};
    for (const auto& p : d.knots)
        keep(d.starts, better(p.first, p.second));
    attach(d.starts, {mark});
    d.X = d.Y = {fifth_arm()};
    for (;;) {
        d.E = d.starts;
        attach(d.E, d.X);
        d.F = {mark};
        attach(d.F, d.Y);
        bool changed = false;
        for (const auto& p : d.E) {
            const Table u = x3(p), v = y3(p);
            changed |= keep(d.Y, v);
            changed |= keep(d.X, better(u, v));
            changed |= keep(d.X, join(m, v));
            changed |= keep(d.Y, y3(v));
            changed |= keep(d.X, better(x3(u), y3(v)));
        }
        for (const auto& p : d.F) {
            const Table u = x3(p);
            changed |= keep(d.Y, join(c, p));
            changed |= keep(d.X, u);
            changed |= keep(d.Y, join(c, u));
            changed |= keep(d.X, x3(u));
        }
        if (!changed) return d;
    }
}

void verify_mixed(const Mixed& d) {
    assert(!truncate_values);
    expect(d.knots, {b, h});
    const Two arms = knot_arms();
    for (const auto& p : d.knots) {
        expect(d.knots, {join(p.first, arms.first), join(p.second, arms.second)});
        expect(d.starts, better(p.first, p.second));
    }
    for (const auto& p : d.starts) {
        expect(d.starts, join(p, mark));
        expect(d.E, p);
    }
    expect(d.F, mark);
    expect(d.X, fifth_arm());
    expect(d.Y, fifth_arm());
    for (const auto& p : d.E) {
        for (const auto& q : d.X) expect(d.E, join(p, q));
        expect(d.X, better(x3(p), y3(p)));
        expect(d.X, join(m, y3(p)));
        expect(d.X, better(x3(x3(p)), y3(y3(p))));
        expect(d.Y, y3(p));
        expect(d.Y, y3(y3(p)));
    }
    for (const auto& p : d.F) {
        for (const auto& q : d.Y) expect(d.F, join(p, q));
        expect(d.Y, join(c, p));
        expect(d.X, x3(p));
        expect(d.X, x3(x3(p)));
        expect(d.Y, join(c, x3(p)));
    }
}

void mixed() {
    const Mixed d = generate_mixed();
    cout << "mixed " << d.knots.size() << " " << d.starts.size() << " " << d.E.size()
         << " " << d.F.size() << " " << d.X.size() << " " << d.Y.size() << '\n';
    truncate_values = false;
    verify_mixed(d);
    cout << "inclusions " << inclusions << '\n';
    int minimum = 1000, count = 0;
    auto test = [&](const Table& p) {
        int value = margin(p);
        assert(value > 0);
        minimum = min(minimum, value);
        ++count;
    };
    auto report = [&](const string& root) {
        cout << "root " << root << " " << count << " minimum " << minimum << '\n';
        minimum = 1000;
        count = 0;
    };
    for (const auto& p : d.E) test(p);
    report("E");
    for (const auto& p : d.F)
        for (const auto& q : d.Y)
            test(join(p, q));
    report("F");
    // 色の並びは両端を除く。長さ四では左右の対称性を使う。
    auto path = [&](const string& colors, const Family& left,
                    const Family& right, int positions) {
        auto at = [&](int i) { return colors[i] == 'c' ? c : m; };
        for (int j = 0; j < positions; ++j) {
            Family L = left, R = right;
            for (int i = 0; i <= j; ++i) L = prefix(at(i), L);
            for (int i = int(colors.size()) - 1; i > j; --i) R = prefix(at(i), R);
            for (const auto& p : L)
                for (const auto& q : R)
                    test(join(p, q));
            report(colors + to_string(j + 1));
        }
    };
    const auto all = unite(d.E, d.F);
    path("c", d.F, d.F, 1);
    path("mc", d.E, all, 2);
    path("mcm", d.E, d.E, 2);
    path("cmc", d.F, d.F, 2);
    path("mcmc", d.E, all, 4);
}
