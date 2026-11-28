// Compute whether an integer interval contains a reflection-symmetric, 4-AP-free
// set of a prescribed size. Build with c++ -O3 -std=c++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <optional>
#include <set>
#include <vector>

using Mask = __uint128_t;
using Word = std::uint64_t;

Mask singleton(int position) {
    return Mask{1} << position;
}

int cardinality(Mask set) {
    return std::popcount(static_cast<Word>(set)) +
           std::popcount(static_cast<Word>(set >> 64));
}

int first_element(Mask set) {
    Word low = static_cast<Word>(set);
    return low != 0 ? std::countr_zero(low)
                    : 64 + std::countr_zero(static_cast<Word>(set >> 64));
}

using Graph = std::array<Mask, 71>;

struct Search {
    int length;
    int target;
    int pairs;
    std::array<std::vector<Mask>, 71> incident;
    std::uint64_t nodes = 0;

    // Project each forbidden progression onto the reflection pairs.
    // If the center is absent, a progression through it cannot occur.
    std::set<Mask> forbidden_sets() const {
        std::set<Mask> edges;
        for (int step = 1; 3 * step < length; ++step) {
            for (int start = 1; start + 3 * step <= length; ++start) {
                Mask edge = 0;
                bool through_center = false;
                for (int j = 0; j < 4; ++j) {
                    int x = start + j * step;
                    int orbit = std::min(x, length + 1 - x) - 1;
                    if (orbit == pairs) through_center = true;
                    else edge |= singleton(orbit);
                }
                if (!through_center || target % 2 == 1) edges.insert(edge);
            }
        }
        return edges;
    }

    // A solution using the candidates must form a clique in compatible.
    // Each color class is an independent set in that graph. Constructing
    // the classes in order also bounds every prefix of order.
    static int color(Mask candidates, const Graph& compatible,
                     std::array<int, 71>& order, std::array<int, 71>& bound) {
        int size = 0;
        int colors = 0;
        while (candidates) {
            ++colors;
            Mask available = candidates;
            while (available) {
                int x = first_element(available);
                Mask chosen = singleton(x);
                order[size] = x;
                bound[size] = colors;
                ++size;
                candidates ^= chosen;
                available &= ~(chosen | compatible[x]);
            }
        }
        return size;
    }

    std::optional<Mask> extend(Mask selected, Mask candidates,
                               const Graph& compatible, int required) {
        if (required == 0) return selected;
        if (cardinality(candidates) < required) return std::nullopt;
        ++nodes;
        std::array<int, 71> order, bound;
        int size = color(candidates, compatible, order, bound);
        for (int p = size - 1; p >= 0; --p) {
            if (bound[p] < required) break;
            int x = order[p];
            Mask choice = singleton(x);
            candidates ^= choice;
            Mask selected_next = selected | choice;
            Mask available = candidates & compatible[x];
            if (cardinality(available) < required - 1) continue;
            Graph graph_next = compatible;
            bool admissible = true;
            for (Mask edge : incident[x]) {
                Mask missing = edge & ~selected_next;
                if (missing == 0) {
                    admissible = false;
                    break;
                }
                if (missing & ~available) continue;
                if (cardinality(missing) == 1) {
                    available &= ~missing;
                } else if (cardinality(missing) == 2) {
                    int a = first_element(missing);
                    int b = first_element(missing ^ singleton(a));
                    graph_next[a] &= ~singleton(b);
                    graph_next[b] &= ~singleton(a);
                }
            }
            if (admissible) {
                auto found = extend(selected_next, available, graph_next, required - 1);
                if (found) return found;
            }
        }
        return std::nullopt;
    }

    std::optional<Mask> run() {
        Mask candidates = singleton(pairs) - 1;
        Graph graph{};
        for (int x = 0; x < pairs; ++x) graph[x] = candidates ^ singleton(x);
        auto edges = forbidden_sets();
        for (Mask edge : edges) {
            bool minimal = true;
            for (Mask s = (edge - 1) & edge; s; s = (s - 1) & edge) {
                if (edges.contains(s)) { minimal = false; break; }
            }
            if (!minimal) continue;
            if (cardinality(edge) == 1) candidates &= ~edge;
            if (cardinality(edge) == 2) {
                int a = first_element(edge);
                int b = first_element(edge ^ singleton(a));
                graph[a] &= ~singleton(b);
                graph[b] &= ~singleton(a);
            }
            for (Mask s = edge; s; s &= s - 1) incident[first_element(s)].push_back(edge);
        }
        return extend(0, candidates, graph, target / 2);
    }
};

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int n = std::atoi(argv[1]);
    int target = std::atoi(argv[2]);
    if (n < 1 || n > 143 || target < 0 || target > n) return 2;
    if (n % 2 == 0 && target % 2 == 1) {
        std::cout << "UNSAT 0 nodes\n";
        return 0;
    }
    Search search{n, target, n / 2, {}};
    auto result = search.run();
    if (!result) {
        std::cout << "UNSAT " << search.nodes << " nodes\n";
        return 0;
    }
    std::cout << "SAT";
    for (int x = 1; x <= n; ++x) {
        int orbit = std::min(x, n + 1 - x) - 1;
        bool selected = orbit == n / 2 ? target % 2 == 1 : bool(*result & singleton(orbit));
        if (selected) std::cout << ' ' << x;
    }
    std::cout << '\n';
}
