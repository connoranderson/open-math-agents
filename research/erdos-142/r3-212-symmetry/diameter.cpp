// For each integral or half-integral reflection core of a given normalized
// interval, search ALL ordinary extensions of bounded diameter, including
// positions beyond the normalized interval on either side.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>

constexpr int capacity=768;
constexpr int offset=256;
using Blocked=std::bitset<capacity>;
static Blocked collision[128][128];
static std::vector<int> certificate;
static int idx(int x){return x+offset;}
static void mark(Blocked& b,int x){if(idx(x)>=0&&idx(x)<capacity)b.set(idx(x));}
static bool in(const Blocked& b,int x){return idx(x)>=0&&idx(x)<capacity&&b.test(idx(x));}

static bool extend(const Blocked& core,const std::vector<int>& chosen,
                   const std::vector<int>& avail,int need,int diameter){
  if(!need){certificate=chosen;return true;}
  for(size_t i=0;i+need<=avail.size();i++){
    int x=avail[i]; std::vector<int> subset=chosen,next;subset.push_back(x);
    Blocked newcore=core;mark(newcore,x);
    for(size_t j=i+1;j<avail.size();j++){
      int y=avail[j];
      if(std::abs(y-x)>diameter||in(core,2*x-y)||in(core,2*y-x))continue;
      if((x+y)%2==0&&in(core,(x+y)/2))continue;
      next.push_back(y);
    }
    if(extend(newcore,subset,next,need-1,diameter))return true;
  }
  return false;
}
int main(int argc,char**argv){
  if(argc!=4)return 2;
  int n=std::stoi(argv[1]),m=n/2,target=std::stoi(argv[2]),D=std::stoi(argv[3]);
  if(m>128||m<1||target<0||target>n||D>255||D<n-1)return 2;
  for(int a=0;a<m;a++)for(int b=0;b<m;b++){
    auto& mask=collision[a][b];
    for(int x:{a,n-1-a})for(int y:{b,n-1-b}) {
      if(x==y)continue;
      mark(mask,2*x-y);mark(mask,2*y-x);
      if((x+y)%2==0)mark(mask,(x+y)/2);
    }
  }
  std::map<int,uint64_t> freq,counts;
  std::map<int,std::vector<int>> examples;
  for(std::string line;std::getline(std::cin,line);){
    std::istringstream input(line);std::vector<int> reps,A;
    Blocked core{};
    for(int i;input>>i;){
      if(i<1||i>m||in(core,i-1))return 3;
      reps.push_back(i-1);A.push_back(i-1);A.push_back(n-i);
      mark(core,i-1);mark(core,n-i);
    }
    if(reps.empty()||!input.eof()||int(A.size())>target)return 3;
    auto [small,large]=std::minmax_element(A.begin(),A.end());
    Blocked blocked{};
    for(size_t i=0;i<reps.size();i++)for(size_t j=0;j<=i;j++)blocked|=collision[reps[i]][reps[j]];
    if((core&blocked).any())return 4;
    blocked|=core;
    std::vector<int> avail;
    for(int x=*large-D;x<=*small+D;x++)if(!in(blocked,x))avail.push_back(x);
    ++counts[avail.size()];
    int need=std::min<int>(target-A.size(),avail.size());
    while(!extend(core,{},avail,need,D))--need;
    int maximum=A.size()+need;++freq[maximum];
    if(!examples.count(maximum)){
      A.insert(A.end(),certificate.begin(),certificate.end());
      std::sort(A.begin(),A.end());
      if(A.back()-A.front()>D)return 5;
      examples[maximum]=A;
    }
  }
  for(auto [s,k]:counts)std::cout<<"allowed "<<s<<" "<<k<<"\n";
  for(auto [s,k]:freq){
    std::cout<<"max "<<s<<" "<<k<<"\nexample";
    int shift=1-examples[s][0];
    for(auto x:examples[s])std::cout<<" "<<x+shift;
    std::cout<<"\n";
  }
}
