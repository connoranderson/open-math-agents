#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using Bits=uint64_t;
constexpr int n=50, kept=38;
constexpr Bits all=(Bits(1)<<n)-1;
std::vector<Bits> edges;
std::vector<Bits> audited;
uint64_t nodes=0;
void finish(Bits available,Bits holes,int left) {
    if(!left){audited.push_back(all^holes);return;}
    while(__builtin_popcountll(available)>=left){
        Bits bit=available&-available;available^=bit;
        finish(available,holes|bit,left-1);
    }
}
void traverse(Bits forcedIn,Bits holes,int budget){
    ++nodes;Bits tight=0,used=0;int width=n+1,packing=0;
    for(Bits edge:edges){
        if(edge&holes)continue;
        Bits live=edge&~forcedIn;
        int size=__builtin_popcountll(live);
        if(!size)return;
        if(size<width){width=size;tight=live;}
        if(!(live&used)){used|=live;if(++packing>budget)return;}
    }
    if(!tight){finish(all&~(forcedIn|holes),holes,budget);return;}
    while(tight){
        Bits bit=tight&-tight;tight^=bit;
        traverse(forcedIn,holes|bit,budget-1);forcedIn|=bit;
    }
}
std::vector<Bits> read(const char* name){
    std::ifstream in(name);std::vector<Bits> out;Bits x;
    if(!in){std::cerr<<"Missing "<<name<<"\n";std::exit(2);}
    while(in>>std::hex>>x)out.push_back(x);
    return out;
}
Bits reverse(Bits x){
    Bits r=0;for(int i=0;i<n;i++){r=(r<<1)|(x&1);x>>=1;}return r;
}
void check(std::vector<Bits> candidates,const std::vector<Bits>& cores,bool middle){
    if(!middle)candidates.erase(std::remove_if(candidates.begin(),candidates.end(),[](Bits x){return (x&7)!=7;}),candidates.end());
    auto count=candidates.size();
    for(Bits c:cores){Bits r=reverse(c);
        candidates.erase(std::remove_if(candidates.begin(),candidates.end(),[&](Bits s){
            return (s&c)==c || (middle && (s&r)==r);
        }),candidates.end());
    }
    std::cout<<(middle?"middle":"outer")<<" candidates "<<count<<" cores "<<cores.size()<<" uncovered "<<candidates.size()<<"\n";
    if(!candidates.empty())std::exit(3);
}
int main(int argc,char** argv){
    if(argc!=4)return 2;
    for(int d=1;6*d<n;++d)for(int a=0;a+6*d<n;++a){
       Bits edge=0;for(int j=0;j<7;++j)edge|=Bits(1)<<(a+j*d);edges.push_back(edge);
    }
    traverse(0,0,n-kept);std::sort(audited.begin(),audited.end());
    auto original=read(argv[1]);std::sort(original.begin(),original.end());
    if(audited!=original){std::cerr<<"Independent mask enumeration differs\n";return 4;}
    std::cout<<"Unconditional hitting-set enumeration matched "<<audited.size()<<" masks after "<<nodes<<" nodes\n";
    check(audited,read(argv[2]),false);check(audited,read(argv[3]),true);
}
