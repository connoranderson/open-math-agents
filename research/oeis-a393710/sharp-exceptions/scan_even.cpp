#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using u64 = std::uint64_t;
// Every enumerated witness is an odd prime with a nonzero square residue.
template <unsigned Q> constexpr auto square_residues() {
    std::array<bool, Q> result{};
    for (unsigned x = 1; x < Q; ++x) result[x*x%Q] = true;
    return result;
}
template <unsigned Q> bool is_square_residue(u64 n) {
    static constexpr auto table = square_residues<Q>();
    return table[n % Q];
}
struct PrimeTable { unsigned p; std::vector<bool> residues; };
std::vector<PrimeTable> tail;
std::array<u64,1000> counts{};
unsigned max_prime = 0;
u64 first_largest = 0, failures = 0;
unsigned witness(u64 n) {
#define TEST(q) if (is_square_residue<q>(n)) return q;
    TEST(3) TEST(5) TEST(7) TEST(11) TEST(13) TEST(17) TEST(19) TEST(23)
    TEST(29) TEST(31) TEST(37) TEST(41) TEST(43) TEST(47) TEST(53) TEST(59)
    TEST(61) TEST(67) TEST(71) TEST(73) TEST(79) TEST(83) TEST(89) TEST(97)
#undef TEST
    for (const auto& q : tail) if (q.residues[n % q.p]) return q.p;
    return 0;
}
void check(u64 n, u64 low, u64 high) {
    if (n <= low || n > high) return;
    const unsigned q = witness(n);
    if (!q || 2ULL*q*q > n) {
        if (failures++ < 10) std::cerr << "failed " << n << '\n';
    }
    ++counts[q];
    if (q>max_prime) { max_prime=q; first_largest=n; }
}
int main() {
    constexpr u64 low = 100000000ULL, high = 10000000000000000ULL;
    // (100000000+1)^2 exceeds high, allowing floor(sqrt(n))+1.
    constexpr u64 S = 100000001ULL;
    static_assert((S-1)*(S-1)<=high && S*S>high);
    for (unsigned p=101; p<1000; p+=2) {
        bool prime=true;
        for (unsigned j=3; j*j<=p; j+=2) if (p%j==0) prime=false;
        if (!prime) continue;
        std::vector<bool> residues(p);
        for (unsigned j=1;j<p;++j) residues[j*j%p]=true;
        tail.push_back({p, std::move(residues)});
    }
    // thehalvo's evenExceptions puts n=s^2±d or s^2±2d with odd d|s.
    // For odd s just one sign of d is 2 mod 4. For even s both signs of 2d are.
    for (u64 d=1; d<=S; d+=2) {
        for (u64 s=d; s<=S; s+=2*d) {
            u64 n = d%4==1 ? s*s+d : s*s-d;
            check(n, low, high);
        }
        for (u64 s=2*d; s<=S; s+=2*d) {
            check(s*s+2*d,low,high);
            check(s*s-2*d,low,high);
        }
    }
    u64 total=0;
    for (auto count : counts) total += count;
    std::cout << "interval (" << low << "," << high << "]\ncandidates with repetitions " << total
              << "\nfailures " << failures << "\nmaximum witness prime " << max_prime
              << "\nfirst n attaining it " << first_largest << '\n';
    return failures!=0;
}
