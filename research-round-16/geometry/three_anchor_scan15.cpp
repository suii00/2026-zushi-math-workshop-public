// Enumerate necessary placements of two arbitrary points after fixing 22.
// Compile with -std=c++20 -O3 -ftrapv. No floating point arithmetic is used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = __int128;
using Point = std::array<Integer, 3>;
using Mask = uint32_t;
int sign(Integer x) { return (x > 0) - (x < 0); }
Integer gcd(Integer a, Integer b) {
  while (b) {
    Integer r = a % b;
    a = b;
    b = r;
  }
  return a < 0 ? -a : a;
}
Point cross(const Point &a, const Point &b) {
  Point p{a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
  Integer g = gcd(p[0], gcd(p[1], p[2]));
  if (g) {
    if ((p[2] ? p[2] : p[1] ? p[1] : p[0]) < 0)
      g = -g;
    for (auto &v : p)
      v /= g;
  }
  return p;
}
int side(const Point &l, const Point &p) {
  return sign(l[0] * p[0] + l[1] * p[1] + l[2] * p[2]);
}
bool before(const Point &p, const Point &q) {
  Integer x = p[0] * q[2] - q[0] * p[2];
  return x ? x < 0 : p[1] * q[2] < q[1] * p[2];
}
std::string decimal(Integer v) {
  if (v < 0)
    return "-" + decimal(-v);
  std::string s;
  do {
    s.push_back(char('0' + v % 10));
    v /= 10;
  } while (v);
  std::reverse(s.begin(), s.end());
  return s;
}
struct Axis {
  Point line;
  std::vector<int> order;
  std::array<int, 24> signs;
  int score;
};
std::vector<Axis> catalogue(const std::array<Point, 24> &p) {
  std::set<Point> lines;
  for (int i = 0; i < 24; ++i)
    for (int j = 0; j < i; ++j)
      lines.insert(cross(p[i], p[j]));
  std::vector<Axis> axes;
  for (const auto &l : lines) {
    Axis row{l, {}, {}, 0};
    for (int i = 0; i < 24; ++i) {
      int s = side(l, p[i]);
      row.signs[i] = s;
      row.score += s;
      if (!s)
        row.order.push_back(i);
    }
    std::sort(row.order.begin(), row.order.end(),
              [&](int i, int j) { return before(p[i], p[j]); });
    axes.push_back(row);
  }
  return axes;
}
int minimum(int score, int additions) {
  int outside = 2 - additions, result = 25;
  for (int i = 0; i <= outside; ++i) {
    int d = std::abs(score + 2 * i - outside);
    if (d >= 2)
      result = std::min(result, d);
  }
  return result;
}
struct Support {
  Point line;
  std::vector<int> order;
  int score;
  std::vector<std::pair<Mask, bool>> ranks;
};
struct Option {
  bool sliding;
  Point value;
  Mask mask;
};
struct Output {
  std::array<int, 2> dead;
  std::array<int, 3> anchors;
  std::ostream &stream;
  void emit(const Option &a, const Option &b) {
    for (int i : dead)
      stream << i << ' ';
    for (int i : anchors)
      stream << i << ' ';
    for (auto *o : {&a, &b}) {
      stream << o->sliding;
      for (Integer v : o->value)
        stream << ' ' << decimal(v);
      if (o == &a)
        stream << ' ';
    }
    stream << '\n';
  }
};
int rank(const Support &s, const Point &p, const std::array<Point, 24> &base) {
  return std::count_if(s.order.begin(), s.order.end(),
                       [&](int i) { return before(base[i], p); });
}
void scan(const std::array<Point, 24> &base, const std::vector<Axis> &all,
          Output &out) {
  auto [d, e] = out.dead;
  Mask hard = (Mask(1) << 24) - 1;
  if (d >= 0)
    hard &= ~(Mask(1) << d) & ~(Mask(1) << e);
  std::vector<Support> secants;
  std::vector<int> rich;
  for (const auto &l : all) {
    std::vector<int> order;
    for (int i : l.order)
      if (i != d && i != e)
        order.push_back(i);
    const int s = order.size(),
              score = l.score - (d >= 0 ? l.signs[d] + l.signs[e] : 0);
    if (s < 2)
      continue;
    if (s >= 3) {
      for (int j = 0; j < s; ++j)
        if (std::abs(2 * j + 1 - s) > minimum(score, 0))
          hard &= ~(Mask(1) << order[j]);
      rich.push_back(secants.size());
    }
    secants.push_back({l.line, order, score, {}});
  }
  for (int id : rich) {
    auto &l = secants[id];
    int s = l.order.size(), cut = minimum(l.score, 1);
    for (int t = 0; t <= s; ++t) {
      Mask covered = 0;
      for (int j = 0; j < s; ++j)
        if (std::abs(2 * (j + (j >= t)) - s) > cut)
          covered |= Mask(1) << l.order[j];
      l.ranks.push_back({covered & hard, std::abs(2 * t - s) > cut});
    }
  }
  // If both additions share a base secant, this is the only line using both.
  for (const auto &axis : secants) {
    if (std::abs(axis.score) < 2)
      continue;
    Mask todo = hard;
    int s = axis.order.size();
    for (int j = 0; j < s; ++j)
      if (std::abs(2 * j + 1 - s) + 2 > std::abs(axis.score))
        todo &= ~(Mask(1) << axis.order[j]);
    Option sliding{true, axis.line, 0};
    if (!todo) {
      out.emit(sliding, sliding);
      continue;
    }
    std::map<Point, Mask> hits;
    for (int i : rich) {
      const auto &l = secants[i];
      if (l.line == axis.line)
        continue;
      if (std::none_of(l.order.begin(), l.order.end(),
                       [&](int j) { return todo & (Mask(1) << j); }))
        continue;
      auto p = cross(l.line, axis.line);
      if (!p[2] || std::any_of(axis.order.begin(), axis.order.end(),
                               [&](int j) { return base[j] == p; }))
        continue;
      Mask m = l.ranks[rank(l, p, base)].first & todo;
      if (m)
        hits[p] |= m;
    }
    std::vector<Option> partial;
    for (const auto &[p, m] : hits) {
      Option fixed{false, p, m};
      if (m == todo) {
        out.emit(fixed, sliding);
        continue;
      }
      for (const auto &q : partial)
        if ((m | q.mask) == todo)
          out.emit(fixed, q);
      partial.push_back(fixed);
    }
  }
  // Otherwise each pivot of an addition requires a line with >=3 fixed points.
  std::vector<Option> options;
  std::map<Point, std::set<int>> hubs;
  for (int i : rich) {
    const auto &l = secants[i];
    Mask cover = 0;
    bool serves = false;
    for (auto [m, fresh] : l.ranks)
      if (fresh) {
        serves = true;
        cover |= m;
      }
    if (serves)
      options.push_back({true, l.line, cover});
    for (int j : rich) {
      if (j >= i)
        break;
      auto p = cross(l.line, secants[j].line);
      if (!p[2] || std::any_of(l.order.begin(), l.order.end(),
                               [&](int v) { return base[v] == p; }))
        continue;
      hubs[p].insert(i);
      hubs[p].insert(j);
    }
  }
  for (const auto &[p, lines] : hubs) {
    Mask cover = 0;
    bool serves = false;
    for (int id : lines) {
      auto &l = secants[id];
      auto [m, f] = l.ranks[rank(l, p, base)];
      cover |= m;
      serves |= f;
    }
    if (serves)
      options.push_back({false, p, cover});
  }
  for (int i = 0; i < int(options.size()); ++i)
    for (int j = 0; j < i; ++j) {
      const auto &p = options[i], &q = options[j];
      if (hard & ~(p.mask | q.mask))
        continue;
      if ((p.sliding && !q.sliding && !side(p.value, q.value)) ||
          (q.sliding && !p.sliding && !side(q.value, p.value)))
        continue;
      if (!p.sliding && !q.sliding &&
          std::any_of(rich.begin(), rich.end(), [&](int k) {
            return !side(secants[k].line, p.value) &&
                   !side(secants[k].line, q.value);
          }))
        continue;
      out.emit(p, q);
    }
}
int main(int argc, char **argv) {
  if (argc != 5)
    throw std::runtime_error(
        "arguments: point catalogue, anchor triples, deletion pairs, output");
  std::ifstream coordinates(argv[1]), anchors(argv[2]), deletions(argv[3]);
  std::ofstream out(argv[4]);
  if (!coordinates || !anchors || !deletions || !out)
    throw std::runtime_error("failed to open a file");
  std::vector<Point> points;
  int64_t x, y, z;
  while (coordinates >> x >> y >> z) {
    if (z <= 0)
      throw std::runtime_error("nonfinite point");
    points.push_back({x, y, z});
  }
  std::vector<std::array<int, 2>> pairs;
  int d, e;
  while (deletions >> d >> e) {
    if (!(d == -1 && e == -1) && !(0 <= d && d < e && e < 21))
      throw std::runtime_error("bad deletion");
    pairs.push_back({d, e});
  }
  if (points.size() < 24 || pairs.empty())
    throw std::runtime_error("incomplete catalogue or deletion list");
  std::array<Point, 24> base;
  std::copy_n(points.begin(), 21, base.begin());
  int a, b, c;
  int64_t sets = 0;
  while (anchors >> a >> b >> c) {
    if (!(21 <= a && a < b && b < c))
      throw std::runtime_error("bad anchors");
    base[21] = points.at(a);
    base[22] = points.at(b);
    base[23] = points.at(c);
    auto rows = catalogue(base);
    for (auto pair : pairs) {
      Output output{pair, {a, b, c}, out};
      scan(base, rows, output);
      ++sets;
    }
  }
  std::cout << "anchor triples times deletions " << sets << std::endl;
}
