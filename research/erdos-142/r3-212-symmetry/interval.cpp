// Independent enumeration using original progressions to construct orbit conflicts.
// Usage: enumerate LENGTH NUMBER_OF_PAIRS. The singleton of an odd interval is omitted.
// Every nonsingleton reflection-invariant 3-AP-free set omits the fixed point. Writes one line per set of representatives.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using Bits=unsigned __int128;
constexpr unsigned cap=128;
using Rows=std::array<Bits,cap>;
static Rows initial{}, completions[cap]{};
static std::vector<unsigned> selected;
static uint64_t nodes,solutions;
static Bits one(unsigned x) { return Bits(1)<<x; }
static unsigned first(Bits x) {
  uint64_t lo=static_cast<uint64_t>(x);
  return lo?std::countr_zero(lo):64+std::countr_zero(static_cast<uint64_t>(x>>64));
}
static unsigned count(Bits x) {
  return std::popcount(static_cast<uint64_t>(x))+std::popcount(static_cast<uint64_t>(x>>64));
}
static void enumerate(Bits available,const Rows& adj,unsigned needed) {
  ++nodes;
  if (!needed) {
    ++solutions;
    for (auto i:selected) std::cout<<i+1<<' ';
    std::cout<<'\n';
    return;
  }
  if(count(available)<needed) return;
  // Record vertices individually in a sequence of disjoint conflict cliques.
  std::array<unsigned,cap> order,bound; unsigned ix=0,colours=0;
  for(Bits todo=available;todo;) {
    ++colours;
    for(Bits group=todo;group;) {
      unsigned v=first(group); order[ix]=v;bound[ix++]=colours;
      todo^=one(v);group = group&adj[v]&todo;
    }
  }
  // Every witness has a unique last vertex in this ordering.
  for(unsigned j=ix;j>0 && bound[j-1]>=needed;--j) {
    unsigned v=order[j-1]; available^=one(v);
    Bits next=available&~adj[v];
    if(count(next)+1<needed) continue;
    Rows updated;
    for(Bits t=next;t;t&=t-1) {
      unsigned w=first(t);updated[w]=adj[w]|completions[v][w];
    }
    selected.push_back(v);
    enumerate(next,updated,needed-1);
    selected.pop_back();
  }
}
int main(int argc,char**argv) {
  if(argc!=3)return 2;
  unsigned len=std::stoi(argv[1]), m=len/2, wanted=std::stoi(argv[2]);
  if(m==0||m>cap||wanted>m)return 2;
  auto orbit=[len](unsigned x){return std::min(x,len-1-x);};
  for(unsigned step=1;2*step<len;++step)
    for(unsigned start=0;start+2*step<len;++start) {
      std::array<unsigned,3> v{orbit(start),orbit(start+step),orbit(start+2*step)};
      if(std::find(v.begin(),v.end(),m)!=v.end())continue;
      std::sort(v.begin(),v.end());
      if(v[0]==v[1] || v[1]==v[2]) {
        if(v[0]==v[2])return 3;
        initial[v[0]]|=one(v[2]);initial[v[2]]|=one(v[0]);
      } else {
        do {completions[v[0]][v[1]]|=one(v[2]);}
        while(std::next_permutation(v.begin(),v.end()));
      }
    }
  enumerate(m==128?~Bits(0):one(m)-1,initial,wanted);
  std::cerr<<"nodes="<<nodes<<" solutions="<<solutions<<"\n";
}
