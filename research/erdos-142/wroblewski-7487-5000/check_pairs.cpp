// Read one sorted, nonempty list per line. Test every pair as first and middle point.
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

int main() {
    std::uint64_t pairs = 0;
    unsigned sets = 0;
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream row(line);
        std::vector<int> points;
        for (int x; row >> x;) {
            if (x < 0 || x > 10000000 || (!points.empty() && x <= points.back()))
                return 1;
            points.push_back(x);
        }
        if (!row.eof() || points.empty()) return 1;
        std::vector<bool> occupied(points.back() + 1);
        for (int x : points) occupied[x] = true;
        for (std::size_t j = 0; j < points.size(); ++j) {
            for (std::size_t i = 0; i < j; ++i) {
                int z = 2 * points[j] - points[i];
                if (z <= points.back() && occupied[z]) {
                    std::cerr << points[i] << " " << points[j] << " " << z << "\n";
                    return 1;
                }
            }
            pairs += j;
        }
        ++sets;
    }
    if (!sets) return 1;
    std::cout << sets << " distinct finite integer sets. " << pairs
              << " unordered pairs checked. No nonconstant three-term progression.\n";
}
