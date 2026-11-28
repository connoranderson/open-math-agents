// Independent enumeration of all 2^24 polar-and-central prefix assignments.
#include <array>
#include <cstdint>
#include <iostream>
int main() {
  std::array<int,26> xs;
  int n=0;
  for(int i=1;i<=9;i++)xs[n++]=i;
  for(int i=103;i<=110;i++)xs[n++]=i;
  for(int i=204;i<=212;i++)xs[n++]=i;
  uint32_t triples[2600];
  int t=0;
  for(int i=0;i<26;i++)for(int j=i+1;j<26;j++)for(int k=j+1;k<26;k++)
    if(xs[i]+xs[k]==2*xs[j])triples[t++]=(1u<<i)|(1u<<j)|(1u<<k);
  int surviving=0,reflecting=0,orbits=0;
  std::array<int,27> histogram{};
  for(uint32_t u=0;u<(1u<<24);u++){
    uint32_t m=1u|(u<<1)|(1u<<25);
    if(__builtin_popcount(m&15u)<2 || __builtin_popcount((m>>22)&15u)<2 ||
       __builtin_popcount(m&511u)<3 || __builtin_popcount(m>>17)<3)continue;
    bool fail=false;
    for(int j=0;j<t;j++)if((m&triples[j])==triples[j]){fail=true;break;}
    if(fail)continue;
    uint32_t refl=0;
    for(int i=0;i<26;i++)if(m&1u<<i)refl|=1u<<(25-i);
    surviving++;
    if(refl==m)reflecting++;
    if(refl>=m){orbits++;histogram[__builtin_popcount(m)]++;}
  }
  std::cout<<surviving<<' '<<reflecting<<' '<<orbits<<'\n';
  for(int i=0;i<=26;i++)if(histogram[i])std::cout<<i<<" selected: "<<histogram[i]<<'\n';
}
