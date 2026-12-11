// __ORIGINAL_WRITER__

#include <array>
#include <bit>
#include <stdexcept>

int main(int argc, char **argv) {
    static_assert(std::endian::native == std::endian::little);
    if (argc != 3) throw std::invalid_argument("usage: writer-probe OUTPUT empty|nonempty");
    const uint64_t n = std::string(argv[2]) == "empty" ? 0 : 5;
    std::array<uint64_t, 5> values{0, 1, 0xffffffff, 0xffffffff00000000, 17};
    std::array<uint64_t, 5> reversed{17, 0xffffffff00000000, 0xffffffff, 1, 0};
    std::string names[]{"WriterProbe.scalar", "WriterProbe.array", "WriterProbe.empty_values"};
    uint64_t multi[]{2, 3};
    uint64_t zero[]{0};
    FixedPolsInfo columns[]{
        {names[0].size(), reinterpret_cast<uint8_t *>(names[0].data()), 0, nullptr, values.data()},
        {names[1].size(), reinterpret_cast<uint8_t *>(names[1].data()), 2, multi, reversed.data()},
        {names[2].size(), reinterpret_cast<uint8_t *>(names[2].data()), 1, zero, values.data()},
    };
    writeFixedColsBin(argv[1], "Zisk", "WriterProbe", n, 3, columns);
}
