// Exact flip distances through radius five, one root per dihedral orbit.
// Enumerate triangulations recursively by the triangle on the boundary edge.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <vector>
using Mask = unsigned __int128;
struct Hash {
    size_t operator()(Mask m) const {
        uint64_t x = uint64_t(m) ^ (uint64_t(m >> 64) * 0x9e3779b97f4a7c15ULL);
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
};
int low(Mask m) {
    auto lo = uint64_t(m);
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(uint64_t(m >> 64));
}
template<class F> void each(Mask m, F f) {
    while (m) { int e=low(m); m &= m-1; f(e); }
}
void check(int n) {
    const int d=n-3;
    int label[16][16]{};
    std::vector<std::pair<int,int>> chords;
    for (int i=0;i<n;i++) for (int j=i+2;j<n;j++) if (i!=0 || j!=n-1) {
        label[i][j]=label[j][i]=int(chords.size());
        chords.emplace_back(i,j);
    }
    auto bit=[&](int x,int y){return Mask(1)<<label[x][y];};
    std::vector<Mask> triangles[16][16];
    for (int width=1;width<n;width++) for (int i=0;i+width<n;i++) {
        int j=i+width;
        auto& values=triangles[i][j];
        if (width==1) values.push_back(0);
        for (int k=i+1;k<j;k++) {
            Mask extra=(k>i+1?bit(i,k):0)|(j>k+1?bit(k,j):0);
            for (auto left:triangles[i][k]) for(auto right:triangles[k][j])
                values.push_back(left|right|extra);
        }
    }
    const auto& roots=triangles[0][n-1];
    const int count=int(roots.size());
    uint64_t cat=1;
    for (int i=0;i<n-2;i++) cat=cat*(4*i+2)/(i+2);
    assert(count==cat);
    std::unordered_map<Mask,int,Hash> index;
    index.reserve(count);
    for(int i=0;i<count;i++) { auto add=index.emplace(roots[i],i); assert(add.second); }
    std::vector<int> adj(size_t(count)*d);
    std::array<unsigned,16> boundary{};
    for(int i=0;i<n;i++) boundary[i]=(1u<<((i+n-1)%n))|(1u<<((i+1)%n));
    std::vector<int> rot,ref;
    for(auto [i,j]:chords) {
        rot.push_back(label[(i+1)%n][(j+1)%n]);
        ref.push_back(label[(n-i)%n][(n-j)%n]);
    }
    for(int i=0;i<count;i++) {
        Mask m=roots[i]; auto neighbors=boundary;
        each(m,[&](int e){ auto [a,b]=chords[e]; neighbors[a]|=1u<<b; neighbors[b]|=1u<<a; });
        int k=0;
        each(m,[&](int e){
            auto [a,b]=chords[e]; unsigned op=neighbors[a]&neighbors[b];
            assert(__builtin_popcount(op)==2);
            int u=__builtin_ctz(op); int v=__builtin_ctz(op&(op-1));
            auto next=m^bit(a,b)^bit(u,v);
            adj[size_t(i)*d+k++]=index.at(next);
        });
        assert(k==d);
    }
    std::vector<bool> covered(count);
    std::vector<int> stamp(count,-1), queue;
    auto transform=[](Mask m,const std::vector<int>& perm){
        Mask out=0; each(m,[&](int e){out|=Mask(1)<<perm[e];}); return out;
    };
    int orbits=0, zero=0, total=0;
    int64_t minimum=std::numeric_limits<int64_t>::max();
    for(int root=0;root<count;root++) {
        if(covered[root])continue;
        int orbit=0;
        for(int flip=0;flip<2;flip++) {
            auto m=flip ? transform(roots[root],ref) : roots[root];
            for(int k=0;k<n;k++) {
                auto id=index.at(m);
                if(!covered[id]) {covered[id]=true; orbit++;}
                m=transform(m,rot);
            }
        }
        total+=orbit;orbits++;
        int64_t shell[6]={1};queue.clear();queue.push_back(root);stamp[root]=root;
        size_t begin=0;
        for(int k=1;k<=5;k++) {
            size_t end=queue.size();
            for(size_t i=begin;i<end;i++) {
                auto offset=size_t(queue[i])*d;
                for(int j=0;j<d;j++) {
                    int x=adj[offset+j];
                    if(stamp[x]!=root) {stamp[x]=root;queue.push_back(x);}
                }
            }
            shell[k]=queue.size()-end;begin=end;
        }
        assert(shell[1]==d);
        auto gap=shell[4]*shell[4]-shell[3]*shell[5];
        assert(gap>=0 && (n<7 || gap>0));
        minimum=std::min(minimum,gap);
        if(gap==0)zero+=orbit;
    }
    assert(total==count);
    std::cout<<n<<" "<<count<<" "<<orbits<<" "<<minimum<<" "<<zero<<std::endl;
}
int main(int argc,char** argv) {
    int lo=argc>1 ? std::atoi(argv[1]):3, hi=argc>2 ? std::atoi(argv[2]):16;
    if(lo<3 || hi>16 || lo>hi)return 2;
    for(int n=lo;n<=hi;n++) check(n);
}
