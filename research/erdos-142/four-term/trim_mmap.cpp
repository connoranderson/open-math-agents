// Remove LRAT actions outside the dependency cone of the last empty clause.
// The input stays on disk. For each addition we record only its hint offset.
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <system_error>
#include <vector>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

using Cursor = std::size_t;
static const unsigned char *data;
static Cursor length;
static unsigned char byte_at(Cursor &p) {
    if (p >= length) throw std::runtime_error("unexpected end of input");
    return data[p++];
}
static int read_int(Cursor &p) {
    std::uint32_t raw = 0;
    for (int shift = 0; shift <= 28; shift += 7) {
        unsigned b = byte_at(p);
        if (shift == 28 && (b & 0xf0)) throw std::runtime_error("varint overflow");
        raw |= (b & 127u) << shift;
        if (b < 128) return (raw & 1) ? -int(raw >> 1) : int(raw >> 1);
    }
    throw std::runtime_error("invalid integer");
}
static void write_int(int x) {
    unsigned raw = 2u * std::abs(x) + (x < 0);
    while (raw >= 128) { putchar_unlocked((raw & 127) | 128); raw >>= 7; }
    putchar_unlocked(raw);
}
int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("usage: trim_mmap original-clause-count input.binlrat > output.binlrat");
    unsigned inputs = std::stoul(argv[1]);
    int fd = open(argv[2], O_RDONLY);
    struct stat st{};
    if (fd < 0 || fstat(fd, &st) < 0) throw std::system_error(errno, std::generic_category());
    length = st.st_size;
    if (!length) throw std::runtime_error("empty proof");
    auto *region = mmap(nullptr, length, PROT_READ, MAP_PRIVATE, fd, 0);
    if (region == MAP_FAILED) throw std::system_error(errno, std::generic_category());
    data = static_cast<unsigned char *>(region);
    std::vector<Cursor> slots(inputs + 1);
    unsigned final_id = 0, last_id = inputs;
    for (Cursor p = 0; p < length;) {
        auto kind = byte_at(p);
        if (kind == 'd') { while (read_int(p)) {} continue; }
        if (kind != 'a') throw std::runtime_error("invalid action");
        int id = read_int(p);
        if (id <= 0 || unsigned(id) <= last_id) throw std::runtime_error("non-increasing addition ID");
        last_id = id;
        slots.resize(last_id + 1);
        bool empty = read_int(p) == 0;
        if (!empty) while (read_int(p)) {}
        if (empty) final_id = last_id;
        slots[last_id] = p;
        while (read_int(p)) {}
    }
    if (!final_id) throw std::runtime_error("missing contradiction");
    std::vector<bool> needed(last_id + 1);
    needed[final_id] = true;
    for (unsigned id = final_id; id > inputs; --id) {
        if (!needed[id]) continue;
        Cursor p = slots[id];
        if (!p) throw std::runtime_error("absent dependency");
        while (int h = read_int(p)) {
            unsigned dep = std::abs(h);
            if (dep >= id) throw std::runtime_error("forward dependency");
            needed[dep] = true;
        }
    }
    for (unsigned id = 0; id <= inputs; ++id) slots[id] = id;
    unsigned next = inputs;
    for (unsigned id = inputs + 1; id <= last_id; ++id) slots[id] = needed[id] ? ++next : 0;
    std::size_t actions = 0;
    for (Cursor p = 0; p < length;) {
        auto kind = byte_at(p);
        if (kind == 'd') {
            bool emitted = false;
            while (int deleted = read_int(p)) {
                if (deleted < 0 || unsigned(deleted) > last_id) throw std::runtime_error("bad deletion");
                if (!slots[deleted]) continue;
                if (!emitted) { putchar_unlocked('d'); emitted = true; }
                write_int(slots[deleted]);
            }
            if (emitted) { write_int(0); ++actions; }
            continue;
        }
        int id = read_int(p);
        if (!slots[id]) { while (read_int(p)) {} while (read_int(p)) {} continue; }
        putchar_unlocked('a'); write_int(slots[id]);
        while (int literal = read_int(p)) write_int(literal);
        write_int(0);
        while (int hint = read_int(p)) write_int((hint < 0 ? -1 : 1) * int(slots[std::abs(hint)]));
        write_int(0); ++actions;
    }
    if (fflush(stdout) || ferror(stdout)) throw std::runtime_error("failed to write proof");
    fprintf(stderr, "%u retained additions, %zu actions.\n", next - inputs, actions);
    return 0;
} catch (const std::exception &e) { fprintf(stderr, "%s\n", e.what()); return 1; }
