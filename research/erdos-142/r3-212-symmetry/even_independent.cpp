// Exhaustive search for a three-progression-free extension which is invariant under reflection of [1, 2m].
// Compile with a C++20 compiler supporting unsigned __int128.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = unsigned __int128;
using Graph = std::array<Mask, 128>;

static Mask bit(int index) { return Mask(1) << index; }

static int first(Mask set) {
  auto lower = static_cast<uint64_t>(set);
  return lower ? std::countr_zero(lower)
               : 64 + std::countr_zero(static_cast<uint64_t>(set >> 64));
}

static int size(Mask set) {
  return std::popcount(static_cast<uint64_t>(set))
       + std::popcount(static_cast<uint64_t>(set >> 64));
}

// Representatives are the positions in the left half of the interval.
static int half_length;
static bool three_points(int a, int b, int c) {
  return a != b && a != c && b != c &&
         (a+b == 2*c || a+c == 2*b || b+c == 2*a);
}
static bool progression(int a, int b, int c) {
  int r=2*half_length+1;
  for (int x : {a,r-a}) for (int y : {b,r-b}) for (int z : {c,r-c}) {
    if (three_points(x,y,z)) return true;
  }
  return false;
}
static bool pair_conflict(int a, int b) {
  return a!=b && (progression(a,a,b) || progression(a,b,b));
}

class Search {
 public:
  Search(const std::vector<int>& pins, const std::vector<int>& forbidden)
      : pins_(pins), forbidden_(forbidden) {}

  bool extension(int target) {
    std::array<bool, 213> pinned{}, excluded{};
    for (int x : pins_) {
      if (x < 1 || x > half_length || pinned[x]) throw std::runtime_error("invalid pin");
      pinned[x] = true;
    }
    for (int x : forbidden_) {
      if (x < 1 || x > half_length || excluded[x]) throw std::runtime_error("invalid exclusion");
      excluded[x] = true;
      if (pinned[x]) return false;
    }
    for (int x : pins_) for (int y : pins_) for (int z : pins_) {
      if (progression(x, y, z)) return false;
    }

    std::vector<int> free;
    for (int x = 1; x <= half_length; ++x) {
      if (pinned[x] || excluded[x]) continue;
      bool impossible = false;
      for (int a : pins_) impossible |= pair_conflict(a,x);
      for (int a : pins_) for (int b : pins_) impossible |= progression(a, b, x);
      if (!impossible) free.push_back(x);
    }
    if (free.size() > 128) throw std::runtime_error("split to at most 128 free positions");

    // The ranking changes the traversal order only.
    std::vector<std::pair<int, int>> ranked;
    for (int x : free) {
      int degree = 0;
      for (int y : free) {
        if (pair_conflict(x,y)) { ++degree; continue; }
        for (int a : pins_) {
          if (progression(x, y, a)) { ++degree; break; }
        }
      }
      ranked.emplace_back(-degree, x);
    }
    std::sort(ranked.begin(), ranked.end());
    for (auto [degree, value] : ranked) points_.push_back(value);

    Graph edges{};
    int n = static_cast<int>(points_.size());
    for (int i = 0; i < n; ++i) {
      for (int j = i + 1; j < n; ++j) {
        if (pair_conflict(points_[i], points_[j])) { edges[i] |= bit(j); edges[j] |= bit(i); }
        for (int a : pins_) {
          if (progression(points_[i], points_[j], a)) {
            edges[i] |= bit(j);
            edges[j] |= bit(i);
            break;
          }
        }
        for (int h = 0; h < n; ++h) {
          if (progression(points_[i], points_[j], points_[h])) thirds_[i][j] |= bit(h);
        }
        thirds_[j][i] = thirds_[i][j];
      }
    }
    Mask available = n == 128 ? ~Mask(0) : bit(n) - 1;
    return visit(edges, available, target - static_cast<int>(pins_.size()));
  }

  uint64_t solutions = 0;
  std::vector<int> witness;
  uint64_t calls() const { return calls_; }

 private:
  // Adjacency means that the two positions form a progression with an already
  // chosen point. The classes below are cliques for this conflict relation.
  bool visit(const Graph& edges, Mask available, int needed) {
    ++calls_;
    if (needed <= 0) {
      ++solutions;
      for (int x : pins_) std::cout << x << ' ';
      for (int x : witness) std::cout << x << ' ';
      std::cout << '\n';
      return false;
    }
    if (size(available) < needed) return false;

    std::array<Mask, 128> classes;
    int count = 0;
    for (Mask remaining = available; remaining;) {
      Mask group = 0;
      for (Mask next = remaining; next;) {
        int x = first(next);
        group |= bit(x);
        next &= edges[x];
      }
      classes[count++] = group;
      remaining ^= group;
    }

    // Each group contributes at most one new point. Enumerate each choice
    // in the last group. The next loop iteration enumerates choosing none.
    while (count >= needed) {
      Mask group = classes[--count];
      available ^= group;
      while (group) {
        int x = first(group);
        group &= group - 1;
        Mask next = available & ~edges[x];
        Graph next_edges;
        for (Mask rest = next; rest; rest &= rest - 1) {
          int y = first(rest);
          next_edges[y] = edges[y] | thirds_[x][y];
        }
        witness.push_back(points_[x]);
        visit(next_edges, next, needed - 1);
        witness.pop_back();
      }
    }
    return false;
  }

  const std::vector<int>& pins_;
  const std::vector<int>& forbidden_;
  std::vector<int> points_;
  Mask thirds_[128][128]{};
  uint64_t calls_ = 0;
};

int main(int argc, char** argv) {
  if (argc != 3) return 2;
  half_length = std::stoi(argv[1]);
  if (half_length < 1 || half_length > 128) return 2;
  int target = std::stoi(argv[2]);
  int id, pin_count, exclusion_count;
  while (std::cin >> id >> pin_count >> exclusion_count) {
    if (pin_count < 0 || exclusion_count < 0) return 2;
    std::vector<int> pins(pin_count), excluded(exclusion_count);
    for (auto& x : pins) if (!(std::cin >> x)) return 2;
    for (auto& x : excluded) if (!(std::cin >> x)) return 2;
    Search search(pins, excluded);
    search.extension(target);
    std::cerr << "calls=" << search.calls() << " solutions=" << search.solutions << std::endl;
  }
  return std::cin.eof() ? 0 : 2;
}
