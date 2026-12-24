// Check possible increasing ranks at the rich-line intersections of each
// carrier. Input geometry is encoded by collinear_subset15.py using
// arbitrary-precision integers.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using Mask = std::uint32_t;
constexpr int originalCount = 21;

struct Line {
  Mask positive, on = 0;
  std::vector<int> order;
};
struct Hit {
  int group, line, rank, direction;
};
struct Axis {
  std::array<long long, 3> coefficients;
  Mask positive, on;
  std::vector<Hit> hits;
};
struct Option {
  int offset;
  Mask pivots;
};
struct Group {
  std::vector<Option> options;
  Mask available = 0;
};
using RankOptions = std::array<std::array<std::vector<Option>, 6>, 2>;

bool cover(const std::vector<Group> &groups, const std::vector<Mask> &suffix,
           size_t position, int previous, Mask missing) {
  if (!missing)
    return true;
  if (missing & ~suffix[position])
    return false;
  for (const auto &option : groups[position].options) {
    if (option.offset > previous && (missing & option.pivots) &&
        cover(groups, suffix, position + 1, option.offset,
              missing & ~option.pivots))
      return true;
  }
  return cover(groups, suffix, position + 1, previous, missing);
}

Mask hardPivots(const std::vector<Line> &lines, Mask retained) {
  Mask hard = retained;
  for (const auto &line : lines) {
    std::vector<int> order;
    for (int j : line.order)
      if (retained & (1u << j))
        order.push_back(j);
    // The surviving original lines contain at most five points. With zero
    // new on the line only the two ends of a size-four or size-five line can
    // rotate.
    if (order.size() >= 4)
      hard &= ~((1u << order.front()) | (1u << order.back()));
  }
  return hard;
}

std::vector<RankOptions> rankOptions(const std::vector<Line> &lines,
                                     Mask retained, Mask hard, int odd) {
  const int size = std::popcount(retained);
  const int parity = (odd + size + 1) % 2;
  std::vector<RankOptions> table(lines.size());
  for (size_t i = 0; i < lines.size(); ++i) {
    const auto &line = lines[i];
    const int on = std::popcount(line.on & retained);
    if (on < 3)
      continue;
    const int delta = 2 * std::popcount(line.positive & retained) + on - size;
    for (int direction : {-1, 1}) {
      for (size_t rank = 0; rank <= line.order.size(); ++rank) {
        auto &options = table[i][direction > 0][rank];
        for (int u = -size; u <= size; ++u) {
          if (std::abs(u) % 2 != parity)
            continue;
          const int outside = std::abs(delta - direction * u);
          if (outside < 2 + odd)
            continue;
          Mask pivots = 0;
          int before = 0;
          for (size_t j = 0; j < line.order.size(); ++j) {
            const Mask bit = 1u << line.order[j];
            if (!(retained & bit))
              continue;
            const int along = std::abs(2 * (before + (j >= rank)) - on);
            if ((hard & bit) && along >= outside + 1 - odd)
              pivots |= bit;
            ++before;
          }
          if (pivots)
            options.push_back({u, pivots});
        }
      }
    }
  }
  return table;
}

int inspect(const Axis &axis, Mask retained, int odd, Mask hard,
            const std::vector<RankOptions> &options) {
  const int size = std::popcount(retained);
  const int delta = 2 * std::popcount(axis.positive & retained) +
                    std::popcount(axis.on & retained) - size;
  if (std::abs(delta) < 2 + odd)
    return 0;
  const Mask missing = hard & ~axis.on;
  Mask available = 0;
  std::vector<Group> groups;
  for (const auto &hit : axis.hits) {
    const auto &row = options[hit.line][hit.direction > 0][hit.rank];
    if (row.empty())
      continue;
    if (static_cast<int>(groups.size()) <= hit.group)
      groups.resize(hit.group + 1);
    auto &group = groups[hit.group];
    for (const Option &option : row) {
      auto prior = std::find_if(
          group.options.begin(), group.options.end(),
          [&](const Option &v) { return v.offset == option.offset; });
      if (prior == group.options.end())
        group.options.push_back(option);
      else
        prior->pivots |= option.pivots;
      group.available |= option.pivots;
    }
    available |= group.available;
  }
  if (missing & ~available)
    return 1;
  std::vector<Mask> suffix(groups.size() + 1, 0);
  for (size_t j = groups.size(); j > 0; --j)
    suffix[j - 1] = suffix[j] | groups[j - 1].available;
  return cover(groups, suffix, 0, -originalCount - 1, missing) ? 3 : 2;
}

int main(int argc, char **argv) {
  if (argc != 4) {
    std::cerr
        << "usage: collinear-subset-ranks geometry retained-masks survivors\n";
    return 2;
  }
  std::ifstream input(argv[1]), deletions(argv[2]);
  std::ofstream output(argv[3]);
  int n, count;
  if (!deletions || !output || !(input >> n >> count) || n != originalCount ||
      count != 18)
    return 2;
  std::vector<Line> lines(count);
  for (auto &line : lines) {
    int size;
    if (!(input >> line.positive >> size) || size < 3 || size > 5)
      return 2;
    line.order.resize(size);
    for (int &j : line.order) {
      if (!(input >> j) || j < 0 || j >= n)
        return 2;
      line.on |= 1u << j;
    }
  }
  std::vector<Axis> axes;
  Axis axis;
  int hits;
  auto &c = axis.coefficients;
  while (input >> c[0] >> c[1] >> c[2] >> axis.positive >> axis.on >> hits) {
    if (hits < 0 || hits > count)
      return 2;
    axis.hits.resize(hits);
    for (auto &h : axis.hits) {
      if (!(input >> h.group >> h.line >> h.rank >> h.direction) ||
          h.line < 0 || h.line >= count || h.group < 0 || h.group >= hits ||
          h.rank < 0 || h.rank > int(lines[h.line].order.size()) ||
          std::abs(h.direction) != 1)
        return 2;
    }
    axes.push_back(axis);
  }
  if (!input.eof() || axes.size() != 34560)
    return 2;
  // A hard pivot unsupported at every possible singleton rank must lie on the
  // carrier. Two such pivots already determine its line.
  std::map<std::pair<Mask, Mask>, int> sidePatterns;
  std::vector<int> every(axes.size());
  std::iota(every.begin(), every.end(), 0);
  std::array<std::vector<int>, originalCount> through;
  std::array<std::array<std::vector<int>, originalCount>, originalCount> pairs;
  for (int index : every) {
    const auto &a = axes[index];
    ++sidePatterns[{a.positive, a.on}];
    for (int p = 0; p < n; ++p)
      if (a.on & (1u << p)) {
        through[p].push_back(index);
        for (int q = p + 1; q < n; ++q)
          if (a.on & (1u << q))
            pairs[p][q].push_back(index);
      }
  }
  Mask retained;
  while (deletions >> retained) {
    if (!retained || retained >= (1u << originalCount))
      return 2;
    const Mask hard = hardPivots(lines, retained);
    for (int odd : {0, 1}) {
      const auto options = rankOptions(lines, retained, hard, odd);
      std::array<int, 4> totals{};
      Mask forced = hard;
      for (const auto &types : options)
        for (const auto &ranks : types)
          for (const auto &list : ranks)
            for (const auto &op : list)
              forced &= ~op.pivots;
      const auto *candidates = &every;
      if (forced) {
        int p = std::countr_zero(forced);
        Mask others = forced & (forced - 1);
        candidates = others ? &pairs[p][std::countr_zero(others)] : &through[p];
      }
      for (const auto &[pattern, multiplicity] : sidePatterns) {
        const auto &[positive, on] = pattern;
        int delta = 2 * std::popcount(positive & retained) +
                    std::popcount(on & retained) - std::popcount(retained);
        if (std::abs(delta) < 2 + odd)
          totals[0] += multiplicity;
      }
      totals[1] = axes.size() - totals[0];
      for (int index : *candidates) {
        const auto &current = axes[index];
        if (forced & ~current.on)
          continue;
        int category = inspect(current, retained, odd, hard, options);
        if (category < 2)
          continue;
        --totals[1];
        ++totals[category];
        if (category == 3) {
          output << retained << ' ' << odd;
          for (long long coefficient : current.coefficients)
            output << ' ' << coefficient;
          output << '\n';
        }
      }
      std::cout << retained << ' ' << odd;
      for (int value : totals)
        std::cout << ' ' << value;
      std::cout << '\n';
    }
  }
  return !deletions.eof() || !output;
}
