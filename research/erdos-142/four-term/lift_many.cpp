// Discharge a list of signed assumption literals in a RUP-only binary LRAT refutation.
// The local input-clause map uses zero for the assumption and global clause IDs
// for every other input. Output is a suffix of the global binary LRAT proof.
// Arguments: next-global-id, comma-separated signed assumptions or 0, input-map, local-LRAT-file.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <sstream>
#include <vector>

namespace {

int read_integer(std::FILE* input) {
    std::uint32_t value = 0;
    for (unsigned shift = 0; shift <= 28; shift += 7) {
        int byte = std::getc(input);
        if (byte == EOF) throw std::runtime_error("Incomplete LRAT integer");
        value |= static_cast<std::uint32_t>(byte & 127) << shift;
        if (byte < 128) {
            int magnitude = static_cast<int>(value >> 1);
            return (value & 1) ? -magnitude : magnitude;
        }
    }
    throw std::runtime_error("Oversize LRAT integer");
}

void write_integer(int literal) {
    std::uint32_t value = 2U * static_cast<unsigned>(std::abs(literal)) + (literal < 0);
    while (value >= 128) {
        std::putchar(static_cast<int>(128 | (value & 127)));
        value >>= 7;
    }
    std::putchar(static_cast<int>(value));
}

void write_list(const std::vector<int>& list) {
    for (int literal : list) write_integer(literal);
    write_integer(0);
}

bool contains(const std::vector<int>& list, int value) {
    return std::find(list.begin(), list.end(), value) != list.end();
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    int next = std::stoi(argv[1]);
    std::string listed(argv[2]);
    std::replace(listed.begin(), listed.end(), ',', ' ');
    std::istringstream assumptions_input(listed);
    std::vector<int> assumptions;
    for (int literal; assumptions_input >> literal;) if (literal) assumptions.push_back(literal);
    std::ifstream mapping(argv[3]);
    std::FILE* input = std::fopen(argv[4], "rb");
    if (!mapping || !input) return 2;
    std::setvbuf(input, nullptr, _IOFBF, 1 << 20);
    std::setvbuf(stdout, nullptr, _IOFBF, 1 << 20);

    std::vector<int> global_id{0};
    for (int id; mapping >> id;) global_id.push_back(id);
    const int last_input = static_cast<int>(global_id.size()) - 1;

    std::vector<bool> live(global_id.size());
    std::vector<int> clause, hints;
    int learned = 0;
    for (int opcode; (opcode = std::getc(input)) != EOF;) {
        hints.clear();
        if (opcode == 'd') {
            for (int id; (id = read_integer(input)) != 0;) {
                // Input clauses remain available to all subsequent prefix proofs.
                if (id > last_input && live.at(id)) {
                    hints.push_back(global_id.at(id));
                    live[id] = false;
                }
            }
            if (!hints.empty()) {
                std::putchar('d');
                write_list(hints);
            }
            continue;
        }
        if (opcode != 'a') throw std::runtime_error("Unknown binary LRAT opcode");
        const int id = read_integer(input);
        clause.clear();
        for (int x; (x = read_integer(input)) != 0;) clause.push_back(x);
        for (int h; (h = read_integer(input)) != 0;) {
            if (h < 0) throw std::runtime_error("A RAT step requires separate justification");
            if (global_id.at(h) != 0) hints.push_back(global_id[h]);
        }
        if (id >= static_cast<int>(global_id.size())) {
            global_id.resize(id + 1);
            live.resize(id + 1);
        }

        // Under the negation of the lifted conclusion, the local assumption
        // is already true. A clause containing that literal lifts to a tautology.
        bool tautological = false;
        for (int assumption : assumptions) if (contains(clause, assumption)) tautological = true;
        if (tautological) continue;
        if (clause.empty()) learned = next;
        for (int assumption : assumptions) {
            if (!contains(clause, -assumption)) clause.push_back(-assumption);
        }

        global_id[id] = next++;
        live[id] = true;
        std::putchar('a');
        write_integer(global_id[id]);
        write_list(clause);
        write_list(hints);
    }
    std::fclose(input);
    if (learned == 0) throw std::runtime_error("Refutation did not derive an empty clause");

    // Keep just the discharged blocking clause when leaving this subproof.
    hints.clear();
    for (std::size_t id = last_input + 1; id < global_id.size(); ++id) {
        if (live[id] && global_id[id] != learned) hints.push_back(global_id[id]);
    }
    if (!hints.empty()) {
        std::putchar('d');
        write_list(hints);
    }
    if (std::fflush(stdout) != 0) return 2;
    std::cerr << next << ' ' << learned << '\n';
}
