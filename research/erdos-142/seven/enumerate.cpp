// Recompute the maxima for seven-term progression-free subsets of [1,n].
// Compile with clang++ or g++ -O3 -std=c++17.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
constexpr int last = 94;
using Mask = __uint128_t;
std::array<int, last + 1> maximum{}, prefix{};
std::array<std::vector<Mask>, last + 1> preceding;
int length, target;
std::uint64_t visited;

// The decisions for positions 1,...,i have been made. prefix[j] gives their
// count in [1,j] for every j <= i. Decisions beyond i can be overwritten.
bool search(int i, Mask selected) {
    ++visited;
    if (i == length) return prefix[i] == target;
    const int pos = i + 1;
    bool can_add = true;
    for (int j = 0; j < pos; ++j) {
        const int width = pos - j;
        if (width < length && prefix[i] + 1 - prefix[j] > maximum[width]) {
            can_add = false;
            break;
        }
    }
    if (can_add) {
        for (Mask previous : preceding[pos]) {
            if ((selected & previous) == previous) {
                can_add = false;
                break;
            }
        }
    }
    if (can_add) {
        prefix[pos] = prefix[i] + 1;
        if (search(pos, selected | (Mask(1) << i))) return true;
    }
    if (prefix[i] + maximum[length - pos] < target) return false;
    prefix[pos] = prefix[i];
    return search(pos, selected);
}
}

int main() {
    for (int pos = 1; pos <= last; ++pos) {
        for (int step = 1; 6 * step < pos; ++step) {
            Mask previous = 0;
            for (int j = 1; j <= 6; ++j)
                previous |= Mask(1) << (pos - j * step - 1);
            preceding[pos].push_back(previous);
        }
    }
    std::vector<int> witness;
    for (length = 1; length <= last; ++length) {
        visited = 0;
        target = maximum[length - 1] + 1;
        const bool found = search(0, 0);
        maximum[length] = maximum[length - 1] + int(found);
        if (found) {
            witness.clear();
            for (int i = 1; i <= length; ++i)
                if (prefix[i] > prefix[i-1]) witness.push_back(i);
        }
        std::cout << length << ' ' << maximum[length] << ' ' << visited << " :";
        for (int x : witness) std::cout << ' ' << x;
        std::cout << '\n';
    }
}
